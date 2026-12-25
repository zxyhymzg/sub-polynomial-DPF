import DPF.Core
import DPF.Coordinates

namespace DPF

variable {P U X I J K : Type}

inductive Layout (P : Type) where
  | leaf (p : P)
  | node (children : Fin 3 → Layout P)

def major (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

def Layout.bad (t : Layout P) (B : P → Bool) : Bool :=
  match t with
  | .leaf p => B p
  | .node c => major ((c 0).bad B) ((c 1).bad B) ((c 2).bad B)

def Layout.covered (t : Layout P) (ps : List P) [DecidableEq P] : Prop :=
  match t with
  | .leaf p => ps.count p = 1
  | .node c => ∀ i, (c i).covered ps

/-- 非持有者的密钥类型 (p = owner → U) 只有一个元素，不用保存比特。 -/
def give [DecidableEq P] (owner : P) (f : U → X → Bool) : Scheme P U X where
  Coins := Unit
  Key p := p = owner → U
  gen u _ _ _ := u
  eval p k x := if h : p = owner then f (k h) x else false

theorem give_hides [DecidableEq P] (owner : P) (f : U → X → Bool)
    (B : P → Bool) (h : B owner = false) : (give owner f).Hides B := by
  intro u v
  refine ⟨Shuffle.same _, ?_⟩
  intro r p hp
  funext eq
  subst p
  simp [h] at hp

theorem give_correct [DecidableEq P] (owner : P) (f : U → X → Bool)
    (ps : List P) (once : ps.count owner = 1) : (give owner f).Computes ps f := by
  intro u r x
  have aux (l : List P) (h : l.count owner ≤ 1) :
      total l (fun p => if p = owner then f u x else false) =
      if l.count owner = 1 then f u x else false := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.count_cons] at h ⊢
      rw [total_cons, ih (by omega)]
      by_cases e : a = owner
      · subst a
        simp at h
        simp [h]
      · simp [e]
  simpa [give, once] using aux ps (by omega)

def mix3 (X : Type) : LinearMix (Fin 3) X X where
  apply v x := Bool.xor (Bool.xor (v 0 x) (v 1 x)) (v 2 x)
  zero _ := rfl
  add f g x := by
    exact (by decide : ∀ a b c d e f : Bool,
      Bool.xor (Bool.xor (Bool.xor a d) (Bool.xor b e)) (Bool.xor c f) =
        Bool.xor (Bool.xor (Bool.xor a b) c) (Bool.xor (Bool.xor d e) f))
         (f 0 x) (f 1 x) (f 2 x) (g 0 x) (g 1 x) (g 2 x)

theorem one_exposed (b : Fin 3 → Bool) (h : major (b 0) (b 1) (b 2) = false) :
    ∃ i, ∀ j, b j = true → j = i := by
  refine ⟨if b 0 then 0 else if b 1 then 1 else 2, ?_⟩
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;>
    cases h₀ : b 0 <;> cases h₁ : b 1 <;> cases h₂ : b 2 <;>
    simp_all [major]

/-- 每个节点按当前的公开任务选择参数，不依赖生成时的秘密和随机带。 -/
structure Step (U X : Type) (f : U → X → Bool) where
  I : Type
  J : Type
  K : Type
  par : Gate.Params U X I J K
  recover : ∀ u r x, (mix3 X).apply (fun i y =>
    Gate.eval par y (Gate.gen par u r i)) x = f u x

def Step.child {f : U → X → Bool} (a : Step U X f) :=
  fun k x => Gate.eval a.par x k

def Step.ofLayers {S T : Type} (w : Coordinates.Layers U X I J S T)
    (G : X → U → Bool) (B : X → Gate.Bits I → Gate.Bits S)
    (h₁ : Coordinates.First w G B) (h₂ : Coordinates.Second w B) :
    Step U X (fun u x => G x u) where
  I := I
  J := J
  K := S × T
  par := Coordinates.params w
  recover u r x := Coordinates.correct w G B h₁ h₂ u x r

/-- 每个节点可以有不同的宽度和维数。Plan 的类型检查强制子任务
    正好求值父节点的本地函数，不能换成可另外公开的父密钥。 -/
inductive Plan (P X : Type) : (U : Type) → (U → X → Bool) → Layout P → Type 1 where
  | leaf {U : Type} {f : U → X → Bool} (p : P) : Plan P X U f (.leaf p)
  | node {U : Type} {f : U → X → Bool} {c : Fin 3 → Layout P} (a : Step U X f)
      (sub : ∀ i, Plan P X (Gate.Key a.J a.K) a.child (c i)) : Plan P X U f (.node c)

variable [DecidableEq P] {f : U → X → Bool} {t : Layout P}

def Plan.compile {U : Type} {f : U → X → Bool} {t : Layout P} (d : Plan P X U f t) : Scheme P U X :=
  match d with
  | .leaf p => give p f
  | .node a sub =>
    assemble (Gate.gen a.par) (fun i => (sub i).compile) (mix3 X).apply

theorem Plan.correct (d : Plan P X U f t) (ps : List P) (hc : t.covered ps) :
    d.compile.Computes ps f := by
  induction d with
  | leaf p => exact give_correct p _ ps hc
  | node a sub ih =>
    exact assemble_computes (Gate.gen a.par) (fun i => (sub i).compile)
      (mix3 X) ps _ (fun _ => a.child) (fun i => ih i (hc i)) a.recover

/-- 同一个人可以持有多个叶子。用父节点的双射保持唯一暴露的子秘密，
    再对其余子树独立使用归纳假设。 -/
theorem Plan.private_tree (d : Plan P X U f t) (B : P → Bool) (h : t.bad B = false) :
    d.compile.Hides B := by
  induction d with
  | leaf p => exact give_hides p _ B h
  | @node U f c a sub ih =>
    let b := fun i => (c i).bad B
    apply assemble_hides (Gate.gen a.par) (fun i => (sub i).compile) (mix3 X).apply B b ih
    obtain ⟨i, hi⟩ := one_exposed b h
    intro u v
    refine ⟨⟨Gate.mask a.par u v i, Gate.mask a.par v u i,
      Gate.mask_inv a.par u v i, Gate.mask_inv a.par v u i⟩, ?_⟩
    intro r j hj
    rw [hi j hj]
    exact Gate.private_view a.par u v i r

end DPF
