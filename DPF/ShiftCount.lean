import DPF.ShiftTest

/-!
The sparse checks and the candidate list both have size at most
2^(4 (j+1)^3 2^j). For b input bits and J minimal with J³ w_J ≥ b,
both counts are bounded by (2^b)^216 for every j ≤ J.
These are finite bounds on a GF(2) system, not a formal cost semantics
for Gaussian elimination or for the subsequent evaluation algorithm.
-/
namespace DPF.Shift

theorem width_pow (j : Nat) : width j + 1 = 2^(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [width,Nat.pow_succ _ (j+1),←ih]
    omega

theorem index_le (j : Nat) : indexBound j ≤ (j+1)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [indexBound,Nat.pow_two,Nat.mul_succ,Nat.succ_mul]
    rw [Nat.pow_two] at ih
    omega

def systemExp (j : Nat) := 4 * ((j+1)^3 * 2^j)

theorem rows_length (L : Row) (k d : Nat) (hl : 1 ≤ L.length) :
    (testRows L k d).length ≤ (L.length+1)^(L.length + (k+1)*d) := by
  have h₁ : (words L k).length + 1 ≤ (L.length+1)^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_succ,Nat.add_comm (_ * L.length)]
    exact Nat.add_le_add (words_le _ _) (Nat.mul_pos (Nat.pow_pos (by omega)) hl)
  rw [testRows,cart_length,Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (words_le _ _) (Nat.le_trans (words_le _ _) (Nat.pow_le_pow_left h₁ _))

theorem exponent_le (j : Nat) :
    (j+1) * (width j + (indexBound j + 1)*2^j) ≤ systemExp j := by
  have hw := width_pow j
  rw [Nat.pow_succ] at hw
  have hs : 1 ≤ (j+1)^2 := Nat.pow_pos (by omega)
  have hi := index_le j
  calc
    _ ≤ (j+1) * (4 * (j+1)^2 * 2^j) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ 2 * 2^j + (indexBound j + 1)*2^j := Nat.add_le_add_right (by omega) _
        _ = (2 + (indexBound j + 1))*2^j := (Nat.add_mul _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold systemExp; rw [Nat.pow_succ (j+1) 2]; ac_rfl

theorem system_size (j : Nat) (L : Row) (hl : L.length = width j) :
    (dictionary L (indexBound j) (2^j) j).length ≤ 2^systemExp j ∧
    (testRows L (indexBound j) (2^j)).length ≤ 2^systemExp j := by
  have h := width_pow j
  have hj : j < 2^j := Nat.lt_two_pow_self
  have h' := h
  rw [Nat.pow_succ] at h'
  have hw : 1 ≤ L.length := by omega
  have target : (L.length+1)^(L.length+(indexBound j+1)*2^j) ≤ 2^systemExp j := by
    rw [hl,h,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (exponent_le j)
  constructor
  · apply Nat.le_trans (dictionary_length _ _ _ _)
    apply Nat.le_trans _ target
    apply Nat.pow_le_pow_right (by omega)
    rw [Nat.succ_mul]
    omega
  · exact Nat.le_trans (rows_length _ _ _ hw) target

theorem systemExp_mono {j J : Nat} (h : j ≤ J) : systemExp j ≤ systemExp J :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by decide) h))

def groupCapacity (J : Nat) := J^3 * width J

theorem systemExp_group {j J b : Nat} (hj : j ≤ J) (hb : 1 ≤ b)
    (hm : J ≤ 1 ∨ groupCapacity (J-1) < b) :
    systemExp j ≤ b*216 := by
  apply Nat.le_trans (systemExp_mono hj)
  by_cases h : J ≤ 1
  · apply Nat.le_trans (systemExp_mono h)
    change 64 ≤ b * 216
    omega
  · have hcap : (J-1)^3 * width (J-1) < b := hm.resolve_left h
    have h₁ : (J+1)^3 ≤ 3^3 * (J-1)^3 := by
      have h₀ : J+1 ≤ 3*(J-1) := by omega
      have he : (3*(J-1))^3 = 3^3 * (J-1)^3 := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
      rw [←he]
      exact Nat.pow_le_pow_left h₀ _
    have h₂ : 2^J ≤ 2*width (J-1) := by
      have hx := width_pow (J-1)
      have hp : 1 ≤ width (J-1) := by
        have h₂ : (1:Nat) < 2^(J-1+1) := Nat.pow_lt_pow_right (a:=2) (m:=0) (by decide) (by omega)
        omega
      rw [show J-1+1 = J by omega] at hx
      omega
    calc
      _ ≤ 4 * ((3^3 * (J-1)^3) * (2*width (J-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
      _ = ((J-1)^3 * width (J-1)) * (4 * 3^3 * 2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_lt hcap)

theorem grouped_system {j J b : Nat} (hj : j ≤ J) (hb : 1 ≤ b)
    (hm : J ≤ 1 ∨ groupCapacity (J-1) < b)
    (L : Row) (hl : L.length = width j) :
    let cols := dictionary L (indexBound j) (2^j) j
    let rows := testRows L (indexBound j) (2^j)
    cols.length ≤ (2^b)^216 ∧ rows.length ≤ (2^b)^216 ∧
    (∃ p : Expr, p.Nodup ∧ p ⊆ cols ∧ p.length ≤ (2^b)^216 ∧
       ∀ u ∈ rows, row p u = mon L (indicator u.1)) ∧
    (∀ p : Expr, p ⊆ cols → (∀ u ∈ rows, row p u = mon L (indicator u.1)) →
       Valid (indexBound j) (2^j) j p ∧ ∀ z y, delta (eval p) z y = mon L z) := by
  obtain ⟨hc,hr⟩ := system_size j L hl
  have bound : 2^systemExp j ≤ (2^b)^216 := by
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (systemExp_group hj hb hm)
  obtain ⟨p,hn,hp,_,he⟩ := compact_tower j L hl
  exact ⟨Nat.le_trans hc bound,Nat.le_trans hr bound,
     ⟨p,hn,hp,Nat.le_trans (hn.length_le_of_subset hp) (Nat.le_trans hc bound),
      (tests_complete hp).mpr he⟩,
     fun q hq hs => ⟨fun i hi => valid_dictionary _ _ _ _ i (hq hi),
       (tests_complete hq).mp hs⟩⟩

end DPF.Shift
