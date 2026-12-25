import DPF.RSMain

/-!
# A common size bound for the online construction

Using half of U as the initial level leaves room for the explicit
expansion of each split. The alphabet is larger, so that the resulting
number of digit positions still suffices to encode all addresses.
-/
namespace DPF.Time
open Size

def level (S : Nat) := U S / 2
def digits (S : Nat) := 2 ^ level S
def letters (S : Nat) := 2 ^ (2 ^ (level S + 3))
def start (S : Nat) := level S + 6
def cap (S : Nat) := 2 ^ (2 ^ (level S + 128 * (V S * V S)))

/-- All size certificates for one scale and any supported tree height. -/
structure Facts (S h : Nat) : Prop where
  degree : digits S ≤ DigitBounds.D S
  capacity : S < (letters S) ^ (digits S)
  levels : 2*h ≤ level S
  height : level S + 1 ≤ 2 ^ V S
  root : Size.Bound (digits S * letters S * RS.widthBits S) (start S)
  price : Price (V S) (start S) h ≤ cap S
  load : 2 ^ (2 ^ (2*V S+9)) ≤ cap S
  budget : ∀ i, i ≤ level S → Coordinates.hBudget i ≤ cap S
  width : Shift.width (level S) + 1 ≤ cap S
  terms : (RS.widthBits S) ^ (digits S) ≤ cap S
  depth : h + 1 ≤ cap S

private theorem mono {a b : Nat} (h : a ≤ b) : 2^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem square (v : Nat) : v ≤ v*v := by
  cases v with
  | zero => simp
  | succ v => simpa using Nat.mul_le_mul_left (v+1) (show 1 ≤ v+1 by omega)

/-- The integer form of V² = o(U). -/
theorem spare (c : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → 4 ≤ S ∧ c * (V S * V S) ≤ U S := by
  obtain ⟨s₀, h⟩ := Size.envelope_subpoly c 1
  refine ⟨max 4 s₀, ?_⟩
  intro S hs
  have e := h S (Nat.le_trans (Nat.le_max_right _ _) hs)
  rw [Nat.pow_one] at e
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) hs, DigitBounds.large e⟩

private theorem capacity_bound (S : Nat) : S < (letters S) ^ (digits S) := by
  have low : S.log2 < 2^(U S+1) := Nat.lt_log2_self
  unfold letters digits
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (mono (Nat.le_trans low (mono (by unfold level; omega))))

private theorem root_bound (S : Nat) :
    Size.Bound (digits S * letters S * RS.widthBits S) (start S) := by
  let j := level S
  have hu : U S ≤ 2*j+1 := by unfold j level; omega
  have hj : j < 2^j := Nat.lt_two_pow_self
  let x := j + 2^(j+3) + (U S+2)
  have h : x+1 ≤ 2^(j+6) := by
    unfold x
    rw [Nat.pow_add 2 j 3, Nat.pow_add 2 j 6]
    omega
  unfold Size.Bound digits letters RS.widthBits start
  rw [← Nat.pow_add, ← Nat.pow_add]
  change 2^x + 1 ≤ 2^(2^(j+6))
  have hp : 0 < 2^x := Nat.pow_pos (by decide)
  exact Nat.le_trans (show 2^x+1 ≤ 2^(x+1) by rw [Nat.pow_succ]; omega) (mono h)

/-- The explicit shift dictionary has at most cap S terms at every level. -/
private theorem budget_bound {S : Nat} (height : level S + 1 ≤ 2^V S)
    (i : Nat) (hi : i ≤ level S) : Coordinates.hBudget i ≤ cap S := by
  have top : i+1 ≤ 2^V S := by omega
  have idx : Shift.indexBound i ≤ 2^(2*V S) := by
    rw [Nat.mul_comm 2, Nat.pow_mul]
    exact Nat.le_trans (Shift.index_le i) (Nat.pow_le_pow_left top 2)
  have hprod : Shift.indexBound i * 2^i ≤ 2^(2*V S+level S) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul idx (mono hi)
  have hsmall : i ≤ 2^(2*V S+level S) :=
    Nat.le_trans (Nat.le_of_lt top) (mono (by omega))
  have hsum : i + Shift.indexBound i * 2^i ≤ 2^(2*V S+level S+1) := by
    rw [Nat.pow_succ]
    omega
  have hv : 2 ≤ V S := by unfold V; omega
  have hs := square (V S)
  unfold Coordinates.hBudget cap
  rw [Shift.width_pow, ← Nat.pow_mul]
  apply mono
  calc
    _ ≤ 2^V S * 2^(2*V S+level S+1) := Nat.mul_le_mul top hsum
    _ = 2^(V S+(2*V S+level S+1)) := (Nat.pow_add ..).symm
    _ ≤ _ := mono (by omega)

theorem eventually : ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ h, h ≤ 7*V S → Facts S h := by
  obtain ⟨s₀, large⟩ := spare 256
  refine ⟨s₀, ?_⟩
  intro S hs h hh
  obtain ⟨base, huge⟩ := large S hs
  have hv : 2 ≤ V S := by unfold V; omega
  have hsquare := square (V S)
  have hu : 12 ≤ U S := by omega
  have pow := (Size.scale base).2.2
  have height : level S + 1 ≤ 2^V S := by unfold level; omega
  have levels : 2*h ≤ level S := by unfold level; omega
  have w : Shift.width (level S) + 1 ≤ cap S := by
    rw [Shift.width_pow]
    unfold cap
    exact mono (Nat.le_trans (Nat.lt_two_pow_self (n := level S)) (mono (by omega)))
  refine ⟨?_,capacity_bound S,levels,height,root_bound S,?_,?_,budget_bound height,w,?_,?_⟩
  · exact Nat.le_trans (show digits S ≤ DigitBounds.a S from mono (by unfold level; omega))
      (DigitBounds.degree hu).2.1
  · have hstep : h*(4*V S+7) ≤ 77*(V S*V S) := by
      calc
        _ ≤ 7*V S * (11*V S) := Nat.mul_le_mul hh (by omega)
        _ = 7*11*(V S*V S) := by ac_rfl
        _ = _ := rfl
    unfold Price start cap
    exact mono (mono (by omega))
  · exact mono (mono (by omega))
  · unfold RS.widthBits digits cap
    rw [← Nat.pow_mul]
    apply mono
    calc
      _ ≤ 2^(V S) * 2^(level S) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(V S + level S) := (Nat.pow_add ..).symm
      _ ≤ _ := mono (by omega)
  · rw [Shift.width_pow] at w
    exact Nat.le_trans (show h+1 ≤ level S+1 by omega)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) w)

/-- A fixed polynomial in cap S repeated O(V) times is eventually at most S.
The cutoff depends only on the two constants, independently of p. -/
theorem subpolynomial (k n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → (cap S)^(k*(V S+1)+n) ≤ S := by
  obtain ⟨s₀, large⟩ := spare (2*(128+2*k+n))
  refine ⟨s₀, ?_⟩
  intro S hs
  obtain ⟨base, huge⟩ := large S hs
  have hv : 2 ≤ V S := by unfold V; omega
  have hsq := square (V S)
  have hk : k*(V S+1) ≤ 2*k*(V S*V S) := by
    rw [Nat.mul_assoc 2, Nat.mul_left_comm 2 k]
    exact Nat.mul_le_mul_left _ (by omega)
  have hn : n ≤ n*(V S*V S) := by
    simpa using Nat.mul_le_mul_left n (show 1 ≤ V S*V S by omega)
  rw [Nat.mul_assoc 2, Nat.add_mul, Nat.add_mul] at huge
  have hpay : level S + 128*(V S*V S) + (k*(V S+1)+n) ≤ U S := by
    unfold level
    omega
  unfold cap
  rw [← Nat.pow_mul]
  apply Nat.le_trans _ (Size.scale base).1
  apply mono
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
    (by rw [← Nat.pow_add]; exact mono hpay)

end DPF.Time
