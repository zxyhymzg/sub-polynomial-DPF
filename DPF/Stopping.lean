import DPF.Short
import DPF.Parameters
import DPF.Asymptotic

/-!
The stopping time is chosen from the public integer parameters alone.
No real arithmetic or limit assumptions are needed: the sampler iterates
are rational, and an explicit bound witnesses that the test eventually passes.
-/
namespace DPF
open Size (U V)
open Sampler (ideal sufficient_depth)

private theorem starting_point {p t w : Nat} (hp : 2*t < p)
    (hw : 2*p ≤ w * (p - 2*t)) :
    ∃ γ x : Rat, 2*(p:Rat)*γ + 2*t = p ∧ 2*x = 1-γ ∧
      1 ≤ (w:Rat)*γ ∧ 0 ≤ x ∧ 2*x ≤ 1 ∧ 0 ≤ γ := by
  let γ : Rat := ((p-2*t : Nat) : Rat) / (2*(p:Rat))
  let x : Rat := (1-γ) / 2
  have hpos := Rat.natCast_pos.mpr (show 0 < p by omega)
  have hd : 0 < 2*(p:Rat) := by grind
  have he : γ*(2*(p:Rat)) = ((p-2*t : Nat) : Rat) := Rat.div_mul_cancel (by grind)
  have hstart : x * 2 = 1-γ := Rat.div_mul_cancel (by decide)
  have hsum : (((p-2*t) + 2*t : Nat) : Rat) = (p:Rat) := by
    rw [Nat.sub_add_cancel (by omega)]
  rw [Rat.natCast_add,Rat.natCast_mul] at hsum
  have ht := Rat.natCast_nonneg (a:=t)
  have hn := Rat.natCast_nonneg (a:=p-2*t)
  have hg : 0 ≤ γ := by apply Rat.le_of_mul_le_mul_left _ hd; grind
  have hg' : γ ≤ 1 := by apply Rat.le_of_mul_le_mul_left _ hd; grind
  have hs := Rat.natCast_le_natCast.mpr hw
  rw [Rat.natCast_mul,Rat.natCast_mul] at hs
  have hgap : 1 ≤ (w:Rat)*γ := by
    have hx := congrArg (fun z : Rat => (w:Rat)*z) he
    apply Rat.le_of_mul_le_mul_left _ hd
    grind
  exact ⟨γ,x,by grind,by grind,hgap,by grind,by grind,hg⟩

private theorem witnesses {S C p t D : Nat} (hs : 4 ≤ S) (hp : 2*t < p)
    (hd : D ≤ 2^(2*2^V S)) (hw : 2*p ≤ ((U S+1)^C) * (p-2*t)) :
    ∃ (h : Nat) (γ x : Rat), Asymptotic.Choice S C h p t D γ x := by
  obtain ⟨γ,x,hγ,hx,hgap,h₀,h₁,hg⟩ := starting_point hp hw
  have hsize : 32*(D:Rat) ≤ 2^(2^(V S + 3) : Nat) := by
    have hv : 1 ≤ 2^V S := Nat.pow_pos (by decide)
    have n : 32*D ≤ 2^(2^(V S + 3)) := by
      calc
        _ ≤ 2^5 * 2^(2*2^V S) := Nat.mul_le_mul_left _ hd
        _ = 2^(5+2*2^V S) := (Nat.pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_add 2 (V S) 3]; omega)
    have h := Rat.natCast_le_natCast.mpr n
    rw [Rat.natCast_mul,Rat.natCast_pow] at h
    exact h
  have power : 1 ≤ 2^(C*V S) * (1-2*x) := by
    have hv := (Size.scale hs).2.2
    have hz : (U S+1)^C ≤ 2^(C*V S) := by
      rw [Nat.mul_comm C (V S),Nat.pow_mul]
      exact Nat.pow_le_pow_left (by omega) C
    have hm := Rat.natCast_le_natCast.mpr hz
    rw [Rat.natCast_pow 2] at hm
    rw [show 1-2*x = γ by grind]
    exact Rat.le_trans hgap (Rat.mul_le_mul_of_nonneg_right hm hg)
  have endTest := sufficient_depth h₀ h₁ power hsize
  obtain ⟨h,hstop,hmin⟩ := Parameters.least
    (fun n => ideal x n * (32*(D:Rat)) ≤ 1) ⟨_,endTest⟩
  exact ⟨h,γ,x,hp,hγ,hx,hgap,hstop,hmin⟩

/-- Existence of the least valid stopping time plus all size slack required
by the subsequent parameter selection. S₀ is independent of p, t and D. -/
theorem stopping (C : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ p t D : Nat, 2*t < p → 0 < D →
      D ≤ 2^(2*2^V S) → 2*p ≤ ((U S+1)^C)*(p-2*t) →
      ∃ (h : Nat) (γ x : Rat), Asymptotic.Choice S C h p t D γ x ∧
        h ≤ 2^V S ∧ C*V S+2 ≤ 2^V S ∧ 2*h ≤ U S+10 ∧ 12 ≤ U S := by
  obtain ⟨S₀,hscale⟩ := Direct.large_scale (4*(500*(6*C+12)+4))
  refine ⟨S₀,?_⟩
  intro S hs p t D hp _ hd hw
  obtain ⟨hs',hv⟩ := hscale S hs
  obtain ⟨h,γ,x,hc⟩ := witnesses hs' hp hd hw
  have depth := hc.depth hs' hd
  have hbound := Direct.cubic hv
  have hu := (Size.scale hs').2.1
  have hv₁ : 1 ≤ V S := by omega
  have hv₂ : V S ≤ V S*V S := by simpa using Nat.mul_le_mul_left (V S) hv₁
  have hv₃ : V S*V S ≤ V S*V S*V S := by simpa using Nat.mul_le_mul_left (V S*V S) hv₁
  have e := Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left (6*C+12) (Nat.le_trans hv₂ hv₃))) hbound
  rw [Nat.add_mul (3*C),Nat.mul_assoc 3] at depth
  rw [Nat.add_mul (6*C),Nat.mul_assoc 6] at e
  exact ⟨h,γ,x,hc,by omega,by omega,by omega,by omega⟩

end DPF
