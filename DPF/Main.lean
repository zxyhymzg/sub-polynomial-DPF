import DPF.Tower
import DPF.DigitBounds
import DPF.Stopping
import DPF.Scale

/-!
The original algebraic-geometry route. Only the curve data remain an
external hypothesis. See DPF.RSMain for the unconditional construction.
-/
namespace DPF.Main
open Size DigitBounds

theorem honest_majority (tower : AG.Tower) (C : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S →
      2*t < p → 2*p ≤ (U S+1)^C*(p-2*t) →
      ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange p) t (limit S C) scheme := by
  obtain ⟨s₀,stop⟩ := stopping C
  refine ⟨max (max 4 s₀) (2^(2^12)), ?_⟩
  intro S hs N p t hN hp ht gap
  have base : 4 ≤ S := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hs)
  have enough : s₀ ≤ S := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hs)
  have hu : 12 ≤ U S := large (Nat.le_trans (Nat.le_max_right _ _) hs)
  obtain ⟨pos,degree,lo,hi,card,width,top,abc⟩ := bounds hu
  let ps := List.finRange p
  have hl : ps.length = p := List.length_finRange
  obtain ⟨h,γ,x,c,height,slack,levels,_⟩ :=
    stop S enough ps.length t (D S) (by rwa [hl]) pos degree (by rwa [hl])
  obtain ⟨e,m,L,ε,he,pts,eqD,_,src,over⟩ :=
    Parameters.parameters Parameters.fields base (by rwa [hl] : ps.length ≤ S)
      pos degree lo hi c height slack
  have pow : ∃ k, 1 ≤ k ∧ s S = 2^k :=
    ⟨(64*D S).log2+1, by omega,rfl⟩
  obtain ⟨layer⟩ := tower (s S) e m (D S) (r S) pow he pts pos lo card
  obtain ⟨repr,inj⟩ := encode hu hN
  obtain ⟨z,uniform,correct,privateKeys,bits⟩ := layer.stage ps
    (List.nodup_finRange _) List.mem_finRange L eqD c over src pos lo pts
    levels (by omega) top width (Nat.le_refl _) abc repr inj
  refine ⟨z,uniform,correct,privateKeys,fun i => (bits i).more ?_⟩
  exact General.cost_le (by unfold V; omega) (c.depth base degree)

/-- 每方密钥位数的极限，S₀ 与参与方数量无关。 -/
theorem subpolynomial (tower : AG.Tower) (C n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S →
      2*t < p → 2*p ≤ (U S+1)^C*(p-2*t) →
      (limit S C)^n ≤ S ∧
      ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange p) t (limit S C) scheme := by
  obtain ⟨s₁,h₁⟩ := honest_majority tower C
  obtain ⟨s₂,h₂⟩ := envelope_subpoly (14+11*(3*C+4)) n
  refine ⟨max s₁ s₂, ?_⟩
  intro S hs N p t hn hp ht hg
  exact ⟨h₂ S (Nat.le_trans (Nat.le_max_right _ _) hs),
    h₁ S (Nat.le_trans (Nat.le_max_left _ _) hs) N p t hn hp ht hg⟩

end DPF.Main
