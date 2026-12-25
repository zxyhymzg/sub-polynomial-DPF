import DPF.RSBounds
import DPF.Scale
import DPF.Shamir

/-!
# Many trees with a Reed–Solomon outer code

We construct the sampler fields and the sharing field by iterated quadratic
extensions. The same public layout as in `DPF.Main` works here. Increasing
the initial level to 2U absorbs the longer symbols of the sharing field.
-/

namespace DPF.RS
open Size DigitBounds

private theorem eventual (k : Nat) : ∃ S₀ : Nat, ∀ S, S₀ ≤ S → k ≤ U S :=
  ⟨2^(2^k), fun _ hs => DigitBounds.large hs⟩

/-- Every supported coalition has perfect privacy. The bound is uniform
over all domains and all party counts allowed by the scale S and gap C. -/
theorem honest_majority (C : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S →
      2*t < p → 2*p ≤ (U S+1)^C*(p-2*t) →
      ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange p) t (Main.limit S C) scheme := by
  obtain ⟨s₀, stop⟩ := stopping C
  obtain ⟨s₁, big⟩ := eventual (4*(500*4096+4))
  refine ⟨max (max 4 s₀) s₁, ?_⟩
  intro S hs N p t hN hp ht gap
  have h₀ : max 4 s₀ ≤ S := Nat.le_trans (Nat.le_max_left _ _) hs
  have base : 4 ≤ S := Nat.le_trans (Nat.le_max_left _ _) h₀
  have enough : s₀ ≤ S := Nat.le_trans (Nat.le_max_right _ _) h₀
  have bigU := big S (Nat.le_trans (Nat.le_max_right _ _) hs)
  have hu : 12 ≤ U S := by omega
  obtain ⟨pos, degree, lo, hi, _⟩ := bounds hu
  let ps := List.finRange p
  have hl : ps.length = p := List.length_finRange
  have hp' : ps.length ≤ S := by rwa [hl]
  obtain ⟨h, γ, x, c, height, slack, levels, _⟩ :=
    stop S enough ps.length t (D S) (by rwa [hl]) pos degree (by rwa [hl])
  obtain ⟨_, m, L, ε, _, _, eqD, _, src, over⟩ :=
    Parameters.parameters Parameters.fields base hp' pos degree lo hi c height slack
  -- A nonzero evaluation point for every tree, plus zero for the secret.
  obtain ⟨K, f, ⟨F⟩⟩ := BinaryField.exists_field (U S+2)
  have pts := room base bigU hp' L
  obtain ⟨width, top, abc⟩ := space base hu
  obtain ⟨repr, inj⟩ := encode hu hN
  obtain ⟨z, uniform, correct, privateKeys, bits⟩ :=
    stage F pts ps (List.nodup_finRange _) List.mem_finRange L eqD c over src
      pos (by omega) (by omega) top width (Nat.le_refl _) abc repr inj
  refine ⟨z, uniform, correct, privateKeys, fun i => (bits i).more ?_⟩
  exact General.cost_le (by unfold V; omega) (c.depth base degree)

/-- The per-party key bound is smaller than every fixed positive power of S
for sufficiently large S. -/
theorem subpolynomial (C n : Nat) :
    ∃ S₀ : Nat, ∀ S, S₀ ≤ S → ∀ N p t : Nat, N+1 ≤ S → p ≤ S →
      2*t < p → 2*p ≤ (U S+1)^C*(p-2*t) →
      (Main.limit S C)^n ≤ S ∧
      ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange p) t (Main.limit S C) scheme := by
  obtain ⟨s₁, scheme⟩ := honest_majority C
  obtain ⟨s₂, bits⟩ := envelope_subpoly (14+11*(3*C+4)) n
  refine ⟨max s₁ s₂, ?_⟩
  intro S hs N p t hn hp ht hg
  exact ⟨bits S (Nat.le_trans (Nat.le_max_right _ _) hs),
    scheme S (Nat.le_trans (Nat.le_max_left _ _) hs) N p t hn hp ht hg⟩

end DPF.RS
