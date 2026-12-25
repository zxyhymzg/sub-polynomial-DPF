import DPF.Stopping
import DPF.DigitBounds

/-!
The evaluation field needs one point per tree and a separate secret point.
Its extension degree is proportional to log S. The tree's binary equality
test can still accommodate all d field elements by starting at level 2U.
-/
namespace DPF.RS
open Size DigitBounds

def widthBits (S : Nat) := 2^(U S+2)

/-- The field has room for the entire public layout and the secret point. -/
theorem room {S p h m : Nat} (base : 4 ≤ S) (hu : 4*(500*4096+4) ≤ U S)
    (hp : p ≤ S) (L : Size.Layout (V S) h p m) : m+1 ≤ 2^(widthBits S) := by
  let T := 2^(V S)
  have ht : T ≤ 4 * U S := (Size.scale base).2.1
  have hh : h ≤ 4 * U S := Nat.le_trans L.hle ht
  have hprod : h * (128*T) ≤ 2048 * (U S * U S) := by
    calc
      _ ≤ (4 * U S) * (128 * (4 * U S)) :=
        Nat.mul_le_mul hh (Nat.mul_le_mul_left 128 ht)
      _ = (4 * (128 * 4)) * (U S * U S) := by ac_rfl
      _ = _ := rfl
  have hc := Direct.cubic (k := 4096) hu
  have hu₁ : 1 ≤ U S := by omega
  have hu₂ : U S ≤ U S * U S := by simpa using Nat.mul_le_mul_left (U S) hu₁
  have hu₃ : U S * U S ≤ U S * U S * U S := Nat.mul_le_mul_right _ hu₂
  have hlog : S.log2 < 2^(U S+1) := Nat.lt_log2_self
  have hexp : S.log2+1 + (T + h*(128*T)) + 32*T < widthBits S := by
    unfold widthBits
    rw [Nat.pow_succ] at hlog
    rw [Nat.pow_add _ _ 2]
    omega
  have hp' : p ≤ 2^(S.log2+1) := Nat.le_trans hp (Nat.le_of_lt Nat.lt_log2_self)
  change m < 2^(widthBits S)
  calc
    m ≤ listLen L.n₀ L.R h * 2^(32*T) := L.tower_bound
    _ ≤ (2^(S.log2+1) * 2^(T + h*(128*T))) * 2^(32*T) :=
      Nat.mul_le_mul_right _ (Nat.le_trans (L.length_bound h (Nat.le_refl _))
        (Nat.mul_le_mul_right _ hp'))
    _ = 2^(S.log2+1 + (T + h*(128*T)) + 32*T) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ < 2^(widthBits S) := Nat.pow_lt_pow_right (by decide) hexp

/-- A root at level 2U suffices for an address of d field elements. -/
theorem space {S : Nat} (base : 4 ≤ S) (hu : 12 ≤ U S) :
    d S * widthBits S ≤ Shift.width (2*U S) ∧
    2*U S+1 ≤ 2^V S ∧ a S ≤ 2^(widthBits S) := by
  have hd := (digit_product hu).2
  have h₁ := Nat.mul_le_mul_right (d S) hu
  have h₂ : d S * 4 ≤ a S := by omega
  refine ⟨?_, (Size.scale base).2.2, ?_⟩
  · calc
      d S * widthBits S = d S * 4 * a S := by
        unfold widthBits a
        rw [Nat.pow_add _ _ 2, Nat.mul_comm (2^(U S)), ← Nat.mul_assoc]
      _ ≤ a S * a S := Nat.mul_le_mul_right _ h₂
      _ = 2^(2*U S) := by unfold a; rw [Nat.two_mul, Nat.pow_add]
      _ ≤ Shift.width (2*U S) := Coordinates.pow_le_width _
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_lt Nat.lt_two_pow_self)

end DPF.RS
