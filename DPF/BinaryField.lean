import DPF.FieldSpec
import DPF.Divisor

/-!
# An explicit tower of binary fields

Start with the two-element field and keep a distinguished element a outside
the image of x ↦ x² + x. In the quadratic extension with u² = u + a,
the coefficient of u in (x + yu)² + (x + yu) is y² + y. Thus au works at
the next stage. Concatenating the two coordinate strings doubles the width.
-/

namespace DPF.BinaryField
open Lean.Grind Gate

/- The extra fields of `Lean.Grind.Field` for casts and integer powers are
determined by the characteristic-two operations below. -/
private structure Ops (K : Type) where
  z : K
  e : K
  add : K → K → K
  mul : K → K → K
  inv : K → K
  addZ : ∀ x, add x z = x
  addC : ∀ x y, add x y = add y x
  addA : ∀ x y w, add (add x y) w = add x (add y w)
  dbl : ∀ x, add x x = z
  mulZ : ∀ x, mul z x = z
  mulE : ∀ x, mul x e = x
  mulC : ∀ x y, mul x y = mul y x
  mulA : ∀ x y w, mul (mul x y) w = mul x (mul y w)
  dist : ∀ x y w, mul x (add y w) = add (mul x y) (mul x w)
  ne : z ≠ e
  invZ : inv z = z
  cancel : ∀ x, x ≠ z → mul x (inv x) = e

namespace Ops
variable {K : Type} (f : Ops K)

private theorem invInv (x : K) : f.inv (f.inv x) = x := by
  by_cases h : x = f.z
  · rw [h, f.invZ, f.invZ]
  have h' : f.inv x ≠ f.z := by
    intro w
    have t := f.cancel _ h
    rw [w, f.mulC, f.mulZ] at t
    exact f.ne t
  calc
    _ = f.mul f.e (f.inv (f.inv x)) := by rw [f.mulC, f.mulE]
    _ = x := by rw [← f.cancel x h, f.mulA, f.cancel _ h', f.mulE]

private def cast : Nat → K
  | 0 => f.z
  | 1 => f.e
  | n+2 => f.add (cast (n+1)) f.e

private def pow (x : K) : Nat → K
  | 0 => f.e
  | n+1 => f.mul (pow x n) x

private def ipow (x : K) : Int → K
  | .ofNat n => f.pow x n
  | .negSucc n => f.inv (f.pow x (n+1))

@[instance_reducible] private def field : Field K where
  add := f.add
  mul := f.mul
  natCast := ⟨f.cast⟩
  ofNat n := ⟨f.cast n⟩
  nsmul := ⟨fun n x => f.mul (f.cast n) x⟩
  npow := ⟨f.pow⟩
  add_zero := f.addZ
  add_comm := f.addC
  add_assoc := f.addA
  mul_assoc := f.mulA
  mul_one := f.mulE
  left_distrib := f.dist
  zero_mul := f.mulZ
  mul_comm := f.mulC
  one_mul x := (f.mulC _ _).trans (f.mulE x)
  mul_zero x := (f.mulC _ _).trans (f.mulZ x)
  right_distrib x y w := by
    change f.mul (f.add x y) w = f.add (f.mul x w) (f.mul y w)
    rw [f.mulC, f.dist, f.mulC w x, f.mulC w y]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    cases n with
    | zero => exact ((f.addC _ _).trans (f.addZ f.e)).symm
    | succ n => rfl
  neg := id
  sub := f.add
  intCast := ⟨fun i => f.cast i.natAbs⟩
  zsmul := ⟨fun i x => f.mul (f.cast i.natAbs) x⟩
  neg_add_cancel := f.dbl
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := congrArg (fun n => f.mul (f.cast n) x) (Int.natAbs_neg i)
  intCast_neg i := congrArg f.cast (Int.natAbs_neg i)
  inv := f.inv
  div x y := f.mul x (f.inv y)
  zpow := ⟨f.ipow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := f.ne
  inv_zero := f.invZ
  mul_inv_cancel := f.cancel _
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    change f.ipow x (-n) = f.inv (f.ipow x n)
    match n with
    | .ofNat 0 =>
      have h := f.cancel f.e (Ne.symm f.ne)
      rw [f.mulC, f.mulE] at h
      exact h.symm
    | .ofNat (_+1) => rfl
    | .negSucc n => exact (f.invInv (f.pow x (n+1))).symm

end Ops

private def base : Ops Bool where
  z := false
  e := true
  add := Bool.xor
  mul := Bool.and
  inv := id
  addZ := by decide
  addC := by decide
  addA := by decide
  dbl := by decide
  mulZ := by decide
  mulE := by decide
  mulC := by decide
  mulA := by decide
  dist := by decide
  ne := by decide
  invZ := rfl
  cancel := by decide

section Extension
variable {K : Type} [Field K] {r : Nat}
variable (B : BinaryField K r) (a : K) (ha : ∀ x : K, x*x + x ≠ a)

include B in
private theorem twice (x : K) : x+x = 0 := by
  have eq : B.write (x+x) = B.write 0 := by
    rw [B.map_add, B.map_zero]
    funext i
    simp [add, zero]
  rw [← B.left (x+x), eq, B.left]

/-- Multiply x + yu by its conjugate x + y + yu. -/
private def norm (w : K × K) := w.1*(w.1+w.2) + a*w.2*w.2

include B ha in
private theorem norm_ne {w : K × K} (hw : w ≠ (0,0)) : norm a w ≠ 0 := by
  rcases w with ⟨x,y⟩
  change x*(x+y) + a*y*y ≠ 0
  intro hz
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun h => hw (Prod.ext h hy)
    have h := Field.mul_inv_cancel hx
    have h' := Field.zero_ne_one (α := K)
    grind
  · -- With y nonzero, a vanishing norm would give (x/y)² + x/y = a.
    apply ha (x*y⁻¹)
    have inv := Field.mul_inv_cancel hy
    have dbl := twice B a
    grind

/-- Multiply in the basis (1,u), reducing u² to u + a. -/
private def prod (w v : K × K) : K × K :=
  (w.1*v.1 + a*w.2*v.2, w.1*v.2 + w.2*v.1 + w.2*v.2)

private def inverse (w : K × K) : K × K :=
  ((w.1+w.2)*(norm a w)⁻¹, w.2*(norm a w)⁻¹)

include B ha in
private theorem cancel (w : K × K) (hw : w ≠ (0,0)) :
    prod a w (inverse a w) = (1,0) := by
  apply Prod.ext
  · have e := Field.mul_inv_cancel (norm_ne B a ha hw)
    simp only [prod, inverse, norm] at *
    grind
  · have h := twice B (w.1 * w.2)
    have h' := twice B (w.2 * w.2)
    simp only [prod, inverse]
    grind

private def extend (B : BinaryField K r) (a : K) (ha : ∀ x : K, x*x + x ≠ a) :
    Ops (K × K) where
  z := (0,0)
  e := (1,0)
  add x y := (x.1+y.1, x.2+y.2)
  mul := prod a
  inv := inverse a
  addZ x := Prod.ext (Semiring.add_zero _) (Semiring.add_zero _)
  addC x y := Prod.ext (Semiring.add_comm _ _) (Semiring.add_comm _ _)
  addA x y z := Prod.ext (Semiring.add_assoc _ _ _) (Semiring.add_assoc _ _ _)
  dbl x := Prod.ext (twice B _) (twice B _)
  mulZ x := by apply Prod.ext <;> simp only [prod] <;> grind
  mulE x := by apply Prod.ext <;> simp only [prod] <;> grind
  mulC x y := by apply Prod.ext <;> simp only [prod] <;> grind
  mulA x y z := by apply Prod.ext <;> simp only [prod] <;> grind
  dist x y z := by apply Prod.ext <;> simp only [prod] <;> grind
  ne h := Field.zero_ne_one (α := K) (congrArg Prod.fst h)
  invZ := by apply Prod.ext <;> simp only [inverse] <;> grind
  cancel := cancel B a ha

include B ha in
private theorem next_coefficient (w : K × K) :
    (extend B a ha).add ((extend B a ha).mul w w) w ≠ (0,a) := by
  intro h
  have e := congrArg Prod.snd h
  change w.1*w.2 + w.2*w.1 + w.2*w.2 + w.2 = a at e
  have dbl := twice B (w.1*w.2)
  apply ha w.2
  grind
end Extension

/-- Concatenation identifies the two extension coefficients with a
single string of twice the length. -/
private def join {r : Nat} (x y : Bits (Fin r)) : Bits (Fin (r+r)) :=
  Fin.addCases (motive := fun _ => Bool) x y

private theorem coordinates {K : Type} [Field K] {r : Nat} (B : BinaryField K r)
    (a : K) (ha : ∀ x : K, x*x + x ≠ a) :
    Nonempty (@BinaryField (K × K) (extend B a ha).field (r+r)) := by
  letI : Field (K × K) := (extend B a ha).field
  have sz : Divisor.HasSize K (2^r) := ⟨B.all, B.nodup, B.full, B.size⟩
  obtain ⟨xs,nd,full,len⟩ := sz.prod sz
  refine ⟨⟨xs, nd, full, len.trans (Nat.pow_add 2 r r).symm,
    fun w => join (B.write w.1) (B.write w.2),
    fun v => (B.read (fun i => v (Fin.castAdd r i)), B.read (fun i => v (Fin.natAdd r i))),
    ?_, ?_, ?_, ?_⟩⟩
  · intro w
    simp only [join, Fin.addCases_left, Fin.addCases_right, B.left]
  · intro v
    simp only [B.right]
    funext i
    cases i using Fin.addCases <;> simp only [join, Fin.addCases_left, Fin.addCases_right]
  · change join (B.write 0) (B.write 0) = zero
    rw [B.map_zero]
    funext i
    cases i using Fin.addCases <;> simp only [join, Fin.addCases_left, Fin.addCases_right, zero]
  · intro x y
    change join (B.write (x.1 + y.1)) (B.write (x.2 + y.2)) = _
    rw [B.map_add, B.map_add]
    funext i
    cases i using Fin.addCases <;> simp only [join, Fin.addCases_left, Fin.addCases_right, add]

private theorem build (i : Nat) :
    ∃ K : Type, ∃ f : Field K,
      Nonempty (@BinaryField K f (2^i)) ∧ ∃ a : K, ∀ x : K, x*x + x ≠ a := by
  induction i with
  | zero =>
    letI : Field Bool := base.field
    refine ⟨Bool, base.field, ⟨⟨[false, true], by simp, fun x => by cases x <;> simp,
      rfl, fun x _ => x, fun w => w 0, fun _ => rfl, ?_, rfl, fun _ _ => rfl⟩⟩,
      true, ?_⟩
    · intro w
      funext i
      have e : i = 0 := by omega
      rw [e]
    · intro x
      change ((x && x) ^^ x) ≠ true
      cases x <;> decide
  | succ i ih =>
    obtain ⟨K, f, ⟨B⟩, a, ha⟩ := ih
    rw [Nat.pow_succ, Nat.mul_two]
    exact ⟨K × K, (extend B a ha).field, coordinates B a ha, (0,a), next_coefficient B a ha⟩

/-- A binary field with an additive coordinate system of width 2^i. -/
theorem exists_field (i : Nat) :
    ∃ K : Type, ∃ f : Field K, Nonempty (@BinaryField K f (2^i)) := by
  obtain ⟨K, f, B, _⟩ := build i
  exact ⟨K, f, B⟩

end DPF.BinaryField
