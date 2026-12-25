import Std

/-!
DPF 的正确性和联合隐私。随机带都是从有限集合中均匀抽取的。
用可逆映射描述等概率随机带之间的对应，证明本身不需要预先限制类型大小。
-/
namespace DPF

structure Shuffle (R : Type) where
  fwd : R → R
  bwd : R → R
  left : ∀ r, bwd (fwd r) = r
  right : ∀ r, fwd (bwd r) = r

def Shuffle.same (R : Type) : Shuffle R := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- 外层随机带先重排。每一份内层随机带的置换可以依赖原外层随机带。 -/
def Shuffle.bundle {R I : Type} {T : I → Type} (e : Shuffle R)
    (s : R → ∀ i, Shuffle (T i)) : Shuffle (R × (∀ i, T i)) where
  fwd r := (e.fwd r.1, fun i => (s r.1 i).fwd (r.2 i))
  bwd r := (e.bwd r.1, fun i => (s (e.bwd r.1) i).bwd (r.2 i))
  left r := by simp only [e.left, Shuffle.left]
  right r := by simp only [e.right, Shuffle.right]

def total {P : Type} (l : List P) (f : P → Bool) : Bool :=
  l.foldr (fun p a => Bool.xor (f p) a) false

variable {P U X I R A Y : Type}

@[simp] theorem total_nil (f : P → Bool) : total [] f = false := rfl

@[simp] theorem total_cons (p : P) (l : List P) (f : P → Bool) :
    total (p :: l) f = Bool.xor (f p) (total l f) := rfl

theorem total_zero (l : List P) : total l (fun _ => false) = false := by
  induction l <;> simp_all

theorem total_add (l : List P) (f g : P → Bool) :
    total l (fun p => Bool.xor (f p) (g p)) = Bool.xor (total l f) (total l g) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [total_cons, ih, total_cons, total_cons]
    generalize f p = a; generalize g p = b
    generalize total l f = c; generalize total l g = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

structure Scheme (P U X : Type) where
  Coins : Type
  Key : P → Type
  gen : U → Coins → ∀ p, Key p
  eval : ∀ p, Key p → X → Bool

namespace Scheme
variable (s : Scheme P U X)

def Computes (ps : List P) (f : U → X → Bool) : Prop :=
  ∀ u r x, total ps (fun p => s.eval p (s.gen u r p) x) = f u x

def Hides (B : P → Bool) : Prop :=
  ∀ u v, ∃ e : Shuffle s.Coins, ∀ r p, B p = true →
    s.gen v (e.fwd r) p = s.gen u r p

/-- 在任何给定的联合视图下，产生这个视图的随机带纤维。 -/
def Fiber (B : P → Bool) (u : U) (k : ∀ p, s.Key p) :=
  {r : s.Coins // ∀ p, B p = true → s.gen u r p = k p}

/-- 证明整个联合视图事件的两组随机带等势，包含概率为零的事件。 -/
theorem fibers {B : P → Bool} (h : s.Hides B) (u v : U) (k : ∀ p, s.Key p) :
    ∃ (f : s.Fiber B u k → s.Fiber B v k) (g : s.Fiber B v k → s.Fiber B u k),
      (∀ r, g (f r) = r) ∧ (∀ r, f (g r) = r) := by
  obtain ⟨e, he⟩ := h u v
  let f : s.Fiber B u k → s.Fiber B v k := fun r =>
    ⟨e.fwd r.val, fun p hp => (he _ p hp).trans (r.property p hp)⟩
  let g : s.Fiber B v k → s.Fiber B u k := fun r =>
    ⟨e.bwd r.val, fun p hp => by
      rw [← he _ p hp, e.right]
      exact r.property p hp⟩
  exact ⟨f, g, fun r => Subtype.ext (e.left r.val), fun r => Subtype.ext (e.right r.val)⟩

end Scheme

/-- I 是树的编号，也可取三元分解中的三个角色。R 是父节点的随机带。
    每棵树只收到自己的地址份额，内部随机性按位置独立提供。 -/
def assemble (enc : U → R → I → A) (parts : I → Scheme P A Y)
    (mix : (I → Y → Bool) → X → Bool) : Scheme P U X where
  Coins := R × (∀ i, (parts i).Coins)
  Key p := ∀ i, (parts i).Key p
  gen u r p i := (parts i).gen (enc u r.1 i) (r.2 i) p
  eval p k := mix (fun i => (parts i).eval p (k i))

/-- 对可能泄露的位置，要求外层重排使其地址保持不变。
    其余位置的地址即使全部改变，也可分别重排其独立随机带。 -/
theorem assemble_hides (enc : U → R → I → A) (parts : I → Scheme P A Y)
    (mix : (I → Y → Bool) → X → Bool) (B : P → Bool) (bad : I → Bool)
    (good : ∀ i, bad i = false → (parts i).Hides B)
    (secrecy : ∀ u v, ∃ e : Shuffle R, ∀ r i, bad i = true →
      enc v (e.fwd r) i = enc u r i) :
    (assemble enc parts mix).Hides B := by
  intro u v
  obtain ⟨e, he⟩ := secrecy u v
  have localExists : ∀ r i, ∃ z : Shuffle (parts i).Coins,
      ∀ t p, B p = true → (parts i).gen (enc v (e.fwd r) i) (z.fwd t) p =
        (parts i).gen (enc u r i) t p := by
    intro r i
    cases hb : bad i with
    | false => exact good i hb _ _
    | true =>
      rw [he r i hb]
      exact ⟨Shuffle.same _, fun _ _ _ => rfl⟩
  let z := fun r i => Classical.choose (localExists r i)
  refine ⟨Shuffle.bundle (T := fun i => (parts i).Coins) e z, ?_⟩
  intro r p hp
  funext i
  exact Classical.choose_spec (localExists r.1 i) (r.2 i) p hp

/-- 只需 mix 对所有位置上答案的逐点 XOR 可加。 -/
structure LinearMix (I Y X : Type) where
  apply : (I → Y → Bool) → X → Bool
  zero : ∀ x, apply (fun _ _ => false) x = false
  add : ∀ f g x, apply (fun i y => Bool.xor (f i y) (g i y)) x =
                 Bool.xor (apply f x) (apply g x)

theorem LinearMix.sum (m : LinearMix I Y X) (ps : List P)
    (f : P → I → Y → Bool) (x : X) :
    total ps (fun p => m.apply (f p) x) =
      m.apply (fun i y => total ps (fun p => f p i y)) x := by
  induction ps with
  | nil => exact (m.zero x).symm
  | cons p ps ih => simp only [total_cons, ih, m.add]

theorem assemble_computes (enc : U → R → I → A) (parts : I → Scheme P A Y)
    (m : LinearMix I Y X) (ps : List P) (f : U → X → Bool) (g : I → A → Y → Bool)
    (inner : ∀ i, (parts i).Computes ps (g i))
    (recovery : ∀ u r x, m.apply (fun i => g i (enc u r i)) x = f u x) :
    (assemble enc parts m.apply).Computes ps f := by
  intro u r x
  let localEval := fun p i => (parts i).eval p
     ((parts i).gen (enc u r.1 i) (r.2 i) p)
  refine (m.sum ps localEval x).trans ?_
  have same : (fun i y => total ps (fun p => localEval p i y)) =
      (fun i => g i (enc u r.1 i)) := by
    funext i y
    exact inner i _ _ _
  rw [same]
  exact recovery u r.1 x

end DPF
