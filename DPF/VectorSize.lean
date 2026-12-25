import DPF.Degree
import DPF.Size

/-! The ordered monomial list used in the gate fits the numerical recurrence. -/
namespace DPF.Coordinates
open DPF.Gate
variable {U : Type}

abbrev Q (b : List (U → Bool)) (j : Nat) := Index b (3 * Shift.indexBound j)
abbrev C (b : List (U → Bool)) (j : Nat) := Index b (3 * j)

def vars (b : List (U → Bool)) (j : Nat) : List (Bits (Q b j) → Bool) :=
  (indices b (3 * Shift.indexBound j)).map (fun i q => q i)

theorem indexBound_eq_k (j : Nat) : Shift.indexBound j = Size.k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Shift.indexBound, ih]
    unfold Size.k
    cases j with
    | zero => rfl
    | succ i =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_mul (i+1) (i+1), Nat.mul_succ (i+1) i]
      omega

theorem indices_bound (b : List (U → Bool)) (d : Nat) :
    (indices b d).length ≤ (b.length+1)^d := by
  simpa only [indices, List.length_finRange, Nat.add_comm 1 b.length] using basis_size b d

theorem vars_bound (b : List (U → Bool)) (j : Nat) :
    (vars b j).length ≤ Size.query j b.length := by
  rw [vars, List.length_map, Size.query, ← indexBound_eq_k]
  exact indices_bound _ _

theorem vector_size (b : List (U → Bool)) (j : Nat) :
    3 * ((indices (vars b (j+2)) (3*Shift.indexBound (j+1))).length
    + (indices b (3*(j+2))).length * (indices (vars b (j+2)) (3*(j+1))).length) ≤
    Size.step (j+2) b.length := by
  unfold Size.step Size.query Size.coeff
  have hv := Nat.add_le_add_right (vars_bound b (j+2)) 1
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.le_trans (indices_bound _ _)
    rw [indexBound_eq_k]
    exact Nat.pow_le_pow_left hv _
  · exact Nat.mul_le_mul (indices_bound _ _)
      (Nat.le_trans (indices_bound _ _) (Nat.pow_le_pow_left hv _))

end DPF.Coordinates
