import DPF.AG

/-!
网格插值。字母通过单射嵌入域 K。域运算通过编码在固定的比特基上完成。
下式只需要一次函数保持在小空间内，以及极点阶数的乘法上界。
-/
namespace DPF.AG
open Gate Lean.Grind

variable {I W R L X T M K : Type} {m ℓ D g : Nat} [Field K]
    {a : Basis I W R L m ℓ D g}

structure Grid (a : Basis I W R L m ℓ D g) (X T M K : Type) [Field K] where
  digits : List T
  digitsFull : ∀ t, t ∈ digits
  abc : List M
  abcFull : ∀ z, z ∈ abc
  small : digits.length * abc.length ≤ D
  repr : Option X → T → M
  inj : ∀ u v, repr u = repr v → u = v
  letter : M → K
  distinct : ∀ u v, letter u = letter v → u = v
  write : K → Bits W
  read : Bits W → K
  read_write : ∀ k, read (write k) = k
  write_one : write 1 = a.one
  write_zero : write 0 = zero
  /-- 小空间包含所有常数，且对域上线性组合封闭。 -/
  affine : ∀ f, a.mem 1 f → ∀ c d : K,
    a.mem 1 (fun i => write (c * read (f i) + d))

namespace Grid
variable (z : Grid a X T M K)

def embed (u : X × Bool) (t : T) := z.write (z.letter (z.repr (address u) t))

def enc := a.masks z.embed

def value (x : X) (tm : T × M) (y : Bits (T × W)) : Bits W :=
  let v := z.letter tm.2
  let u := z.letter (z.repr (some x) tm.1)
  z.write ((z.read (fun w => y (tm.1,w)) - v)/(u-v))

theorem normalized (f : Option I → Bits W) (hf : a.mem 1 f) (v u : K) :
    a.mem 1 (fun i => z.write ((z.read (f i)-v)/(u-v))) := by
  have e (x : K) : (x-v)/(u-v) = (u-v)⁻¹*x + (-(u-v)⁻¹*v) := by grind
  simp only [e]
  exact z.affine f hf _ _

def opened (u : X × Bool) : Bits (T × W) := fun j => z.embed u j.1 j.2

theorem factor_mem (u : X × Bool) (r : Bits (T × R)) (x : X) (tm : T × M) :
    a.mem 1 (fun i => z.value x tm (slot z.enc z.opened u r i)) := by
  let t := tm.1
  let f := fun i w => slot z.enc z.opened u r i (t,w)
  have e : f = fun i => add (z.embed u t) (a.small (fun k => r (t,k)) i) := by
    funext i w
    cases i with
    | some i => rfl
    | none => simp [f,slot,opened,a.vanishes,add,zero]
  have hf : a.mem 1 f := by rw [e]; exact a.param _ _
  exact z.normalized f hf (z.letter tm.2) (z.letter (z.repr (some x) t))

variable [DecidableEq M]

def positions (x : X) :=
  (pairs z.digits z.abc).filter (fun j => decide (j.2 ≠ z.repr (some x) j.1))

theorem pmem (x : X) (t : T) (v : M) :
    (t,v) ∈ z.positions x ↔ v ≠ z.repr (some x) t := by
  simp [positions,in_pairs (z.digitsFull t) (z.abcFull v)]

theorem length (x : X) : (z.positions x).length ≤ D := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  have e (ts : List T) : (pairs ts z.abc).length = ts.length * z.abc.length := by
    unfold pairs
    induction ts <;> simp_all [Nat.succ_mul,Nat.add_comm]
  rw [e]; exact z.small

def agrees (u : X × Bool) (_ : X) (j : T × M) :=
  decide (z.repr (address u) j.1 ≠ j.2)

theorem full_match (u : X × Bool) (x : X)
    (h : (z.positions x).all (z.agrees u x) = true) : address u = some x := by
  apply z.inj
  funext i
  by_cases e : z.repr (address u) i = z.repr (some x) i
  · exact e
  · have p := List.all_eq_true.mp h (i,z.repr (address u) i) ((z.pmem _ _ _).mpr e)
    simp [agrees] at p

def factors (bd : D*ℓ < m) :
    Factors z.enc (a.productSpace bd) (T × M) X where
  openValue := z.opened
  positions := z.positions
  len := z.length
  factor := z.value
  agrees := z.agrees
  miss u x j _ h := by
    have e : z.repr (address u) j.1 = j.2 := by simpa [agrees] using h
    change z.write ((z.read (z.write (z.letter (z.repr (address u) j.1))) - z.letter j.2) /
      (z.letter (z.repr (some x) j.1) - z.letter j.2)) = zero
    rw [z.read_write,e,← z.write_zero]
    congr 1; grind
  hit u x h j hj := by
    have diff : z.letter (z.repr (some x) j.1) ≠ z.letter j.2 :=
      fun e => (z.pmem x j.1 j.2).mp hj (z.distinct _ _ e).symm
    change z.write ((z.read (z.write (z.letter (z.repr (address u) j.1))) - z.letter j.2) /
      (z.letter (z.repr (some x) j.1) - z.letter j.2)) = a.one
    rw [z.read_write,z.full_match u x h,← z.write_one]
    congr 1; grind
  affine u r x tm _ := z.factor_mem u r x tm

theorem matchesPoint [DecidableEq X] (bd : D*ℓ < m) (u : X × Bool) (x : X) :
    ((z.factors bd).positions x).all ((z.factors bd).agrees u x) = point u x :=
  grid z.repr z.inj z.positions z.pmem u x

end Grid
end DPF.AG
