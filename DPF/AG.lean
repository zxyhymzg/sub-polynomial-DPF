import DPF.General

/-!
把需要从外部引入的代数几何事实写成求值向量的性质。
I 是有限有理点的编号，none 是秘密点，W 是域元素的比特编号。
R 编号的是在秘密点取零的子空间的二进制基，L 编号的是大空间的基。
-/
namespace DPF.AG
open Gate

def pairs {A B : Type} (as : List A) (bs : List B) :=
  as.flatMap fun a => bs.map fun b => (a,b)

theorem in_pairs {A B : Type} {as : List A} {bs : List B} {a : A} {b : B}
    (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ pairs as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b,hb,rfl⟩⟩

structure Basis (I W R L : Type) (m ℓ D g : Nat) where
  ids : List I
  idsAll : ∀ i, i ∈ ids
  num : ids.length = m
  bits : List W
  bitsAll : ∀ w, w ∈ bits
  one : Bits W
  flag : W
  norm : one flag = true
  mul : Bits W → Bits W → Bits W
  leftOne : ∀ a, mul one a = a
  leftZero : ∀ a, mul zero a = zero
  rightZero : ∀ a, mul a zero = zero
  /-- 第 n 个空间为 L(nℓ P∞) 在所有观测点与秘密点的求值像。 -/
  mem : Nat → (Option I → Bits W) → Prop
  const : mem 0 (fun _ => one)
  product : ∀ {n f h}, mem 1 f → mem n h → mem (n+1) (fun i => mul (f i) (h i))
  small : Bits R → Option I → Bits W
  lin : ∀ i w, Linear.Additive (fun r => small r i w)
  vanishes : ∀ r, small r none = zero
  param : ∀ r a, mem 1 (fun i => add a (small r i))
  spans : ∀ f, mem 1 f → f none = zero → ∃ r, small r = f
  large : Bits L → Option I → Bits W
  linLarge : ∀ i w, Linear.Additive (fun r => large r i w)
  bounded : ∀ v, mem D (large v)
  ambient : ∀ {n f}, n ≤ D → mem n f → ∃ v, large v = f
  /-- 有限点上的零点总数不超过极点总次数。 -/
  distance : ∀ f, mem D f → (∀ i, f (some i) = zero) → f none ≠ zero → m ≤ D*ℓ

variable {I W R L T M X : Type} {m ℓ D g : Nat}
variable (a : Basis I W R L m ℓ D g)

def Basis.space (bound : D*ℓ < m) : Space I W L where
  inputs := pairs a.ids a.bits
  row j v := a.large v (some j.1) j.2
  secret v := a.large v none a.flag
  rowsLin j := a.linLarge (some j.1) j.2
  secretLin := a.linLarge none a.flag
  unique v h := by
    have e : a.large v none = zero := by
      by_cases e : a.large v none = zero
      · exact e
      · have z : ∀ i, a.large v (some i) = zero :=
          fun i => funext fun w => h _ (in_pairs (a.idsAll i) (a.bitsAll w))
        exact False.elim (Nat.not_lt_of_ge (a.distance _ (a.bounded v) z e) bound)
    rw [e]; rfl

def Basis.productSpace (bound : D*ℓ < m) : ProductSpace (a.space bound) D where
  unit := a.one
  flag := a.flag
  unitBit := a.norm
  mul := a.mul
  mul_one := a.leftOne
  mul_zero := a.leftZero
  zero_right := a.rightZero
  level := a.mem
  constant := a.const
  product := a.product
  represent {n f} hn hf := by
    obtain ⟨v,rfl⟩ := a.ambient hn hf
    exact ⟨v,fun _ _ => rfl,rfl⟩

/-- E 的各位用独立的随机带分享，每份为一个域元素。 -/
def Basis.masks (E : X → T → Bits W) : Masks X (T × R) I (T × W) where
  base u _ j := E u j.1 j.2
  noise j r := a.small (fun k => r (j.2.1,k)) (some j.1) j.2.2
  linear j r s := a.lin (some j.1) j.2.2 (fun k => r (j.2.1,k)) (fun k => s (j.2.1,k))

/-- 这是 Riemann–Roch 在小空间上需要给出的插值性质。 -/
def Basis.Interpolation : Prop :=
  ∀ b : I → Bool, 2*g+(a.ids.filter b).length ≤ ℓ →
    ∀ v : I → Bits W, ∃ f, a.mem 1 f ∧ f none = zero ∧ ∀ i, b i = true → f (some i) = v i

theorem zero_total {J : Type} (l : List J) (f : J → Bool) (h : ∀ i ∈ l, f i = false) :
    total l f = false := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [total_cons,h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem i hj))]; rfl

theorem Basis.rank (E : X → T → Bits W) (ts : List T) (full : ∀ t, t ∈ ts)
    (interp : a.Interpolation) (b : I → Bool) (hb : 2*g+(a.ids.filter b).length ≤ ℓ) :
    (a.masks E).Rank b := by
  classical
  let js := pairs (a.ids.filter b) (pairs ts a.bits)
  refine ⟨js,?_,?_⟩
  · intro i hi j
    exact in_pairs (List.mem_filter.mpr ⟨a.idsAll i,hi⟩) (in_pairs (full j.1) (a.bitsAll j.2))
  have active (j : I × T × W) (hj : j ∈ js) : b j.1 = true := by
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hj
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact (List.mem_filter.mp hi).2
  intro j hj ys sub dep
  let v := fun t i w => decide ((i,t,w) = j)
  have lift (t : T) : ∃ r, ∀ i, b i = true → a.small r (some i) = v t i := by
    obtain ⟨f,hf,hz,he⟩ := interp b hb (v t)
    obtain ⟨r,rfl⟩ := a.spans f hf hz
    exact ⟨r,he⟩
  let r : Bits (T × R) := fun x => (lift x.1).choose x.2
  have e (k : I × T × W) (hk : k ∈ js) : (a.masks E).noise k r = decide (k = j) :=
    congrFun ((lift k.2.1).choose_spec k.1 (active k hk)) k.2.2
  have hz := zero_total ys (fun i => (a.masks E).noise i r)
    (fun i hi => by rw [e i (sub i hi).1]; simp [(sub i hi).2])
  rw [dep, e j hj] at hz
  simp at hz

end DPF.AG
