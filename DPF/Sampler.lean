import Std

/-!
Worst-coalition guarantee for the deterministic sampler, in rational
arithmetic. The only spectral premise is a mean-square bound for each list
of smoothed labels. The argument does not assume independence across rounds.
-/
namespace DPF.Sampler

def F (x : Rat) := 3*x*x - 2*x*x*x

def flag : Bool → Rat
  | false => 0
  | true => 1

/-- Conditional majority probability given the first child. -/
def maj : Bool → Rat → Rat
  | false, g => g*g
  | true, g => 2*g - g*g

private theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

private theorem distance {b : Bool} {x g e : Rat}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) (he : 0 ≤ e) :
    e * maj b g ≤ e * maj b x + (g-x)*(g-x) + e*e := by
  rcases Rat.le_total (a := x) (b := g) with h | h
  · have hm : maj b g ≤ maj b x + 2*(g-x) := by
      have h₁ := Rat.mul_nonneg (a := g-x) (b := 2-x-g) (by grind) (by grind)
      have h₂ := Rat.mul_nonneg (a := g-x) (b := x+g) (by grind) (by grind)
      cases b <;> simp only [maj] <;> grind
    have h₃ := Rat.mul_le_mul_of_nonneg_left hm he
    have h₄ := sq (g-x-e)
    grind
  · have hm : maj b g ≤ maj b x := by
      have h₁ := Rat.mul_nonneg (a := x-g) (b := 2-x-g) (by grind) (by grind)
      have h₂ := Rat.mul_nonneg (a := x-g) (b := x+g) (by grind) (by grind)
      cases b <;> simp only [maj] <;> grind
    have h₃ := Rat.mul_le_mul_of_nonneg_left hm he
    have h₄ := sq (g-x)
    have h₅ := sq e
    grind

structure Row where
  label : Bool
  g : Rat
  lo : 0 ≤ g
  hi : g ≤ 1

def total {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  (xs.map f).sum

private theorem sum_distance (rows : List Row) {x e : Rat}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (he : 0 ≤ e) :
    e * total rows (fun a => maj a.label a.g) ≤
    e * (rows.length * x * x + total rows (fun a => flag a.label) * (2*x-2*x*x)) +
    total rows (fun a => (a.g-x)*(a.g-x)) + rows.length * e * e := by
  induction rows with
  | nil => simp [total]; grind
  | cons a rows ih =>
    have h := distance (b := a.label) hx hx' a.lo a.hi he
    have hc : maj a.label x = x*x + flag a.label*(2*x-2*x*x) := by
      cases a.label <;> simp only [maj, flag] <;> grind
    rw [hc] at h
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    grind

/-- The MSE premise is implied by Parseval and the ε-biased shifts.
The other equalities count actual children and pairs of translations. -/
structure Round (x y e : Rat) where
  rows : List Row
  nonempty : 0 < rows.length
  first : total rows (fun a => flag a.label) = rows.length * x
  next : total rows (fun a => maj a.label a.g) = rows.length * y
  mse : total rows (fun a => (a.g-x)*(a.g-x)) ≤ rows.length * e * e

theorem Round.error {x y e : Rat} (r : Round x y e) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 < e) : y ≤ F x + 2*e := by
  have hd := sum_distance r.rows hx hx' (e := e) (by grind)
  rw [r.first, r.next] at hd
  have hm := r.mse
  have hl : 0 < (r.rows.length : Rat) := Rat.natCast_pos.mpr r.nonempty
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos he hl)
  unfold F
  grind

private def slope (x y : Rat) := 3*(x+y)-2*(x*x+x*y+y*y)

private theorem slope_range {x y : Rat}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ slope x y ∧ slope x y ≤ 2 := by
  have h₁ := Rat.mul_nonneg hx (show 0 ≤ 1-x by grind)
  have h₂ := Rat.mul_nonneg hx (show 0 ≤ 1-y by grind)
  have h₃ := Rat.mul_nonneg hy (show 0 ≤ 1-x by grind)
  have h₄ := Rat.mul_nonneg hy (show 0 ≤ 1-y by grind)
  have h₅ := sq (x+y-1)
  have h₆ := sq (2*x-1)
  have h₇ := sq (2*y-1)
  unfold slope
  grind

theorem propagate {x y d : Rat} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hd : 0 ≤ d) (h : x ≤ y+d) :
    F x ≤ F y + 2*d := by
  obtain ⟨hl,hr⟩ := slope_range hx hx' hy hy'
  have h₁ := Rat.mul_le_mul_of_nonneg_right (show x-y ≤ d by grind) hl
  have h₂ := Rat.mul_le_mul_of_nonneg_left hr hd
  unfold slope at h₁ h₂
  unfold F
  grind

private theorem two_pow_ge (n : Nat) : 1 ≤ (2:Rat)^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ n ih => rw [Rat.pow_succ]; grind

private theorem total_range {α : Type} (rows : List α) (f : α → Rat)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ total rows f ∧ total rows f ≤ rows.length := by
  induction rows with
  | nil => simp [total]
  | cons a rows ih =>
    have ha := hf a
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    grind

theorem Round.range {x y e : Rat} (r : Round x y e) : 0 ≤ x ∧ x ≤ 1 := by
  have hx := total_range r.rows (fun a => flag a.label) (by
    intro a; cases a.label <;> simp [flag] <;> decide)
  rw [r.first] at hx
  have hn := Rat.natCast_pos.mpr r.nonempty
  constructor
  · apply Rat.le_of_mul_le_mul_left _ hn
    grind
  · apply Rat.le_of_mul_le_mul_left _ hn
    grind

def ideal (x : Rat) : Nat → Rat
  | 0 => x
  | i+1 => F (ideal x i)

theorem F_range {x : Rat} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ F x ∧ F x ≤ 1 := by
  have h₁ := propagate (x := 0) (y := x) (d := 0) (by decide) (by decide)
    hx hu (by decide) (by grind)
  have h₂ := propagate (x := x) (y := 1) (d := 0) hx hu (by decide) (by decide)
    (by decide) (by grind)
  unfold F at *
  grind

theorem ideal_range {x : Rat} (hx : 0 ≤ x) (hu : x ≤ 1) (i : Nat) :
    0 ≤ ideal x i ∧ ideal x i ≤ 1 := by
  induction i with
  | zero => exact ⟨hx,hu⟩
  | succ i ih => exact F_range ih.1 ih.2

/-- The recurrence for actual bad fractions μ. The proof works separately
for every possible coalition, with the same fixed e and sampler. -/
theorem cumulative {μ : Nat → Rat} {x e : Rat} {h : Nat}
    (hx : 0 ≤ x) (hu : x ≤ 1) (h₀ : μ 0 ≤ x) (he : 0 < e)
    (steps : ∀ i, i < h → Round (μ i) (μ (i+1)) e) :
    μ h ≤ ideal x h + 2*e*(2^h-1) := by
  have aux : ∀ i, i ≤ h → μ i ≤ ideal x i + 2*e*(2^i-1) := by
    intro i
    induction i with
    | zero => intro _; simp only [ideal, Rat.pow_zero]; grind
    | succ i ih =>
      intro hi
      have r := steps i hi
      obtain ⟨h₁,h₂⟩ := r.range
      obtain ⟨h₃,h₄⟩ := ideal_range hx hu i
      have hpow := two_pow_ge i
      have hd := Rat.mul_nonneg (show 0 ≤ 2*e by grind) (show 0 ≤ 2^i-1 by grind)
      have hl := propagate h₁ h₂ h₃ h₄ hd (ih (by omega))
      have hr := r.error h₁ h₂ he
      rw [ideal, Rat.pow_succ]
      grind
  exact aux h (Nat.le_refl _)

/-- The two denominators are the constants in the sampler construction.
This uses inequalities, so choosing a smaller positive e is harmless. -/
theorem final_fraction {μ : Nat → Rat} {x e D : Rat} {h : Nat}
    (hx : 0 ≤ x) (hu : x ≤ 1) (h₀ : μ 0 ≤ x) (he : 0 < e) (hd : 0 < D)
    (steps : ∀ i, i < h → Round (μ i) (μ (i+1)) e)
    (small : e * (256*D*2^h) ≤ 1) (depth : ideal x h * (32*D) ≤ 1) :
    μ h * (16*D) < 1 := by
  have h₁ := cumulative hx hu h₀ he steps
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ D by grind)
  have h₃ := Rat.mul_pos he hd
  grind

/-- After repeating the list and truncating to m slots, b' is the number of
bad trees. If every old entry appears at most c times, then 8D b' ≤ m.
This is an integer statement and hence covers floor rounding in the code. -/
theorem truncated_count {u : Rat} {n b m b' c D : Nat}
    (freq : (b : Rat) = n*u)
    (bound : u * (16 * (D : Rat)) < 1)
    (copies : c*n ≤ 2*m) (bad : b' ≤ c*b) :
    b'*(8*D) ≤ m := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left
    (show u*(16*(D:Rat)) ≤ 1 by grind) (show 0 ≤ (n:Rat) by grind)
  have hb : b * (16*D) ≤ n := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, freq]
    grind
  have h₂ : b'*(16*D) ≤ 2*m := by
    calc
      _ ≤ c*b*(16*D) := Nat.mul_le_mul_right _ bad
      _ = c*(b*(16*D)) := Nat.mul_assoc _ _ _
      _ ≤ c*n := Nat.mul_le_mul_left _ hb
      _ ≤ _ := copies
  rw [← Nat.mul_assoc b' 16 D, Nat.mul_right_comm b' 16 D] at h₂
  rw [← Nat.mul_assoc b' 8 D, Nat.mul_right_comm b' 8 D]
  omega

/-! ## Computing a sufficient depth -/

/-- Once the bad fraction reaches 1/4 it goes below 1/6 in one round. -/
private theorem quarter {x : Rat} (hx : 0 ≤ x) (hq : 4*x ≤ 1) : 6*F x ≤ 1 := by
  have hu : 0 ≤ 1-4*x := by grind
  have hv := Rat.mul_nonneg hx (show 0 ≤ 20-16*x by grind)
  have hw := Rat.mul_nonneg hu (show 0 ≤ 5+20*x-16*x*x by grind)
  unfold F
  grind

/-- While the bad fraction is between 1/4 and 1/2 its gap doubles in at
most three rounds. The single-round lower factor used is 11/8. -/
private theorem growth {x : Rat} (hq : 1 ≤ 4*x) (hh : 2*x ≤ 1) :
    11*(1-2*x) ≤ 8*(1-2*F x) := by
  have h₁ := Rat.mul_nonneg (show 0 ≤ 1-2*x by grind)
    (show 0 ≤ 1-2*(1-2*x) by grind)
  have h₂ := Rat.mul_nonneg h₁ (show 0 ≤ 1+2*(1-2*x) by grind)
  unfold F
  grind

private theorem half {x : Rat} (hx : 0 ≤ x) (hh : 2*x ≤ 1) :
    0 ≤ F x ∧ 2*F x ≤ 1 := by
  have hf := F_range hx (by grind)
  rcases Rat.le_total (a := 4*x) (b := 1) with h | h
  · have := quarter hx h; grind
  · have := growth h hh; grind

private theorem advance {x : Rat} (hx : 0 ≤ x) (hh : 2*x ≤ 1) :
    4*F (F (F x)) ≤ 1 ∨ (1 ≤ 4*x ∧ 2*(1-2*x) ≤ 1-2*F (F (F x))) := by
  obtain ⟨ha,h₁⟩ := half hx hh
  obtain ⟨hb,h₂⟩ := half ha h₁
  rcases Rat.le_total (a := 4*F (F x)) (b := 1) with h₂' | h₂'
  · have := quarter hb h₂'; grind
  rcases Rat.le_total (a := 4*F x) (b := 1) with h₁' | h₁'
  · have := quarter ha h₁'; grind
  rcases Rat.le_total (a := 4*x) (b := 1) with h | h
  · have := quarter hx h; grind
  have hx' := growth h hh
  have ha' := growth h₁' h₁
  have hb' := growth h₂' h₂
  grind

theorem ideal_half {x : Rat} (hx : 0 ≤ x) (hh : 2*x ≤ 1) (i : Nat) :
    0 ≤ ideal x i ∧ 2*ideal x i ≤ 1 := by
  induction i with
  | zero => exact ⟨hx,hh⟩
  | succ i ih => exact half ih.1 ih.2

theorem reach_quarter {x : Rat} {k : Nat}
    (hx : 0 ≤ x) (hh : 2*x ≤ 1) (gap : 1 ≤ 2^k*(1-2*x)) :
    4*ideal x (3*k) ≤ 1 := by
  have aux (j : Nat) :
      4*ideal x (3*j) ≤ 1 ∨ 2^j*(1-2*x) ≤ 1-2*ideal x (3*j) := by
    induction j with
    | zero =>
      right
      rw [Nat.mul_zero, ideal, Rat.pow_zero]; grind
    | succ j ih =>
      obtain ⟨ha,hb⟩ := ideal_half hx hh (3*j)
      have hadv := advance ha hb
      rw [Nat.mul_succ, ideal, ideal, ideal, Rat.pow_succ]
      rcases hadv with h | ⟨h₁,h₂⟩
      · exact Or.inl h
      · rcases ih with h₃ | h₃
        · have := quarter ha h₃
          have hu := (half ha hb).1
          have hf := quarter hu (by grind)
          have hv := (half hu (by grind)).1
          have := quarter hv (by grind)
          grind
        · grind
  have := aux k
  grind

private theorem pow_sum (x : Rat) (i j : Nat) : x^(i+j) = x^i*x^j := by
  induction j with
  | zero => rw [Nat.add_zero, Rat.pow_zero]; grind
  | succ j ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ]; grind

/-- In the second phase 3*F x ≤ (3*x)^2. Each round squares the
denominator in a bound on the scaled bad fraction 3*x. -/
theorem rapid {x : Rat} {j : Nat}
    (hx : 0 ≤ x) (hu : x ≤ 1) (hj : 6*ideal x j ≤ 1) (r : Nat) :
    3*ideal x (j+r)*2^(2^r) ≤ 1 := by
  induction r with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Rat.pow_one]; grind
  | succ r ih =>
    let a := ideal x (j+r)
    let B : Rat := 2^(2^r : Nat)
    have ha : 0 ≤ a := (ideal_range hx hu (j+r)).1
    have hb : 0 ≤ B := Rat.le_of_lt (Rat.pow_pos (by decide : (0:Rat) < 2))
    have hp := Rat.mul_nonneg (show 0 ≤ 3*a by grind) hb
    have ht := Rat.mul_le_mul_of_nonneg_left ih hp
    have hc := Rat.mul_nonneg (sq a) ha
    have hf : 3*F a ≤ 3*a*(3*a) := by unfold F; grind
    have hg := Rat.mul_le_mul_of_nonneg_right hf (sq B)
    rw [Nat.add_succ, ideal, Nat.pow_succ 2 r, Nat.mul_two, pow_sum]
    change 3*F a*(B*B) ≤ 1
    change 3*a*B ≤ 1 at ih
    change 3*a*B*(3*a*B) ≤ 3*a*B*1 at ht
    grind

/-- Take gamma = 1-2*x. With 2^k gamma ≥ 1, r additional squarings
and one transition round, a depth of 3*k+1+r suffices. -/
theorem sufficient_depth {x D : Rat} {k r : Nat} (hx : 0 ≤ x) (hh : 2*x ≤ 1)
    (gap : 1 ≤ 2^k*(1-2*x)) (big : 32*D ≤ 2^(2^r : Nat)) :
    ideal x (3*k+1+r) * (32*D) ≤ 1 := by
  have hq := reach_quarter hx hh gap
  have h₀ := (ideal_half hx hh (3*k)).1
  have hs : 6*ideal x (3*k+1) ≤ 1 := quarter h₀ hq
  have hr := rapid hx (by grind) hs r
  have hp := (ideal_half hx hh (3*k+1+r)).1
  have ha := Rat.mul_le_mul_of_nonneg_left big hp
  grind

end DPF.Sampler
