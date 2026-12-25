import DPF.Sampler
import DPF.Size

/-!
Join the sampler and length calculations. All thresholds are inequalities
of integers or rationals. In particular (U+1)^C is rounded *up* so the
sufficient gap in the text implies the integer premise for integral C.
-/
namespace DPF.Asymptotic
open Sampler Size

/-- The depth is the *least* one satisfying the ideal stopping test, as
in the construction. The definitions of gamma and x are given without
division. The bound on D is part of the input layout in Size. -/
structure Choice (S C h p t D : Nat) (γ x : Rat) : Prop where
  pos : 2*t < p
  gamma : 2*(p:Rat)*γ + 2*t = p
  start : 2*x = 1-γ
  gap : 1 ≤ (((U S+1)^C : Nat) : Rat)*γ
  stop : ideal x h * (32*(D:Rat)) ≤ 1
  least : ∀ i, ideal x i * (32*(D:Rat)) ≤ 1 → h ≤ i

namespace Choice
variable {S C h p t D : Nat} {γ x : Rat}

theorem range (c : Choice S C h p t D γ x) :
    0 < γ ∧ 0 ≤ x ∧ 2*x ≤ 1 := by
  have hp := c.pos
  have h₁ := Rat.natCast_lt_natCast.mpr hp
  rw [Rat.natCast_mul] at h₁
  have h₂ := Rat.natCast_pos.mpr (show 0 < p by omega)
  have h₃ := Rat.natCast_nonneg (a := t)
  have hg := c.gamma
  have hs := c.start
  have hc : 0 < γ := by
    by_cases h : γ ≤ 0
    · have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h₂)
      grind
    · grind
  have hu : γ ≤ 1 := by
    apply Rat.le_of_mul_le_mul_left _ h₂
    grind
  grind

/-- The cyclic initial list puts at most ceil(n/p) leaves in each party.
The initial count bound and the prescribed lower bound on n give μ₀ ≤ x. -/
theorem initial (c : Choice S C h p t D γ x) {n b : Nat} {u : Rat}
    (hn : p ≤ n) (over : 2*(p:Rat) ≤ γ*n)
    (count : b ≤ t * ceilRatio n p) (freq : (b:Rat) = n*u) : u ≤ x := by
  have hp := c.pos
  have hp' := Rat.natCast_pos.mpr (show 0 < p by omega)
  have hn' := Rat.natCast_pos.mpr (show 0 < n by omega)
  have hc : ceilRatio n p * p ≤ n+p :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  have hb : b*p ≤ t*(n+p) := by
    apply Nat.le_trans (Nat.mul_le_mul_right p count)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  have h₁ := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add, freq] at h₁
  have h₂ := Rat.natCast_lt_natCast.mpr hp
  rw [Rat.natCast_mul] at h₂
  have h₃ := Rat.mul_le_mul_of_nonneg_right over (Rat.le_of_lt hp')
  have h₄ := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h₂) (Rat.le_of_lt hp')
  have h₅ := congrArg (fun z : Rat => z*n) c.gamma
  have h₆ := congrArg (fun z : Rat => z*p*n) c.start
  have h₇ := Rat.mul_pos hp' hp'
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hn' hp')
  grind

private theorem required_pow (c : Choice S C h p t D γ x) (hs : 4 ≤ S) :
    1 ≤ 2^(C * V S) * (1-2*x) := by
  have hv := (scale hs).2.2
  have hz : (U S+1)^C ≤ 2^(C*V S) := by
    rw [Nat.mul_comm C (V S), Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hm := Rat.natCast_le_natCast.mpr hz
  rw [Rat.natCast_pow 2] at hm
  have hq := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt c.range.1)
  rw [show 1-2*x = γ by have := c.start; grind]
  exact Rat.le_trans c.gap hq

private theorem degree_pow (v : Nat) (hd : D ≤ 2^(2*2^v)) :
    32*(D:Rat) ≤ 2^(2^(v+3) : Nat) := by
  have ht : 1 ≤ 2^v := Nat.pow_pos (by decide)
  have h : 32*D ≤ 2^(2^(v+3)) := by
    calc
      _ ≤ 2^5*2^(2*2^v) := Nat.mul_le_mul_left _ hd
      _ = 2^(5+2*2^v) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_add 2 v 3]; omega)
  have hc := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_pow] at hc
  exact hc

theorem depth (c : Choice S C h p t D γ x)
    (hs : 4 ≤ S) (hd : D ≤ 2^(2*2^V S)) :
    h ≤ (3*C+4) * V S := by
  obtain ⟨_,hx,hu⟩ := c.range
  have hq := sufficient_depth hx hu (c.required_pow hs) (degree_pow (V S) hd)
  have hh := c.least _ hq
  have hv : 2 ≤ V S := by unfold V; omega
  rw [Nat.add_mul, Nat.mul_assoc 3 C (V S)]
  omega

end Choice

/-- End-to-end sampler count. The privacy budget is floor(m/(4D)).
The inputs explicitly specify the observed initial count, each smoothing
round's MSE certificate, and the upper bound on the number of copies. -/
theorem bad_share {S C h p t m : Nat} {γ x e : Rat} {μ : Nat → Rat}
    (L : Layout (V S) h p m) (c : Choice S C h p t L.D γ x)
    (over : 2*(p:Rat) ≤ γ*L.n₀)
    (init : ∃ b : Nat, b ≤ t * ceilRatio L.n₀ p ∧ (b:Rat) = L.n₀ * μ 0)
    (steps : ∀ i, i < h → Round (μ i) (μ (i+1)) e)
    (he : 0 < e) (hd : 0 < L.D) (small : e*(256*(L.D:Rat)*2^h) ≤ 1)
    {b b' : Nat} (freq : (b:Rat) = listLen L.n₀ L.R h * μ h)
    (bad : b' ≤ ceilRatio m (listLen L.n₀ L.R h) * b) :
    b' ≤ m / (4*L.D) := by
  obtain ⟨b₀,hc,hf⟩ := init
  have hs := c.initial L.enough over hc hf
  obtain ⟨_,hx,hu⟩ := c.range
  have hμ := final_fraction hx (by grind) hs he (Rat.natCast_pos.mpr hd)
    steps small c.stop
  have ht := truncated_count freq hμ (ceil_charge L.long) bad
  apply (Nat.le_div_iff_mul_le (by omega)).2
  exact Nat.le_trans (Nat.mul_le_mul_left b' (show 4*L.D ≤ 8*L.D by omega)) ht

/-- Main quantitative theorem. The actual key length is summed over
possibly different paths; p and t may be functions of S. -/
theorem quadratic {S C h p t m J : Nat} {γ x : Rat}
    (hs : 4 ≤ S) (A : Size.Key (V S) h J p m)
    (c : Choice S C h p t A.layout.D γ x) :
    A.bits ≤ 2^(2^((12+11*(3*C+4))*(V S * V S))) :=
  A.quadratic (by unfold V; omega) (c.depth hs A.layout.degree)

theorem subpoly (C n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ {h J p t m : Nat} {γ x : Rat}
      (A : Size.Key (V S) h J p m), Choice S C h p t A.layout.D γ x →
      A.bits^n ≤ S := by
  obtain ⟨S₀,hh⟩ := Size.subpoly (3*C+4) n
  refine ⟨max 4 S₀, ?_⟩
  intro S hS h J p t m γ x A c
  have hs : 4 ≤ S := Nat.le_trans (Nat.le_max_left _ _) hS
  exact hh S (Nat.le_trans (Nat.le_max_right _ _) hS) (c.depth hs A.layout.degree) A

end DPF.Asymptotic
