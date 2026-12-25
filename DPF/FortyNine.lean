import DPF.RSMain

/-!
# Perfect DPFs with 49 percent corruption and polynomially many parties

We use one public size parameter `S = N^(d+2)` for every `1 ≤ p ≤ N^d`.
Applying the general bound with exponent `n * (d+2)` then gives
`(keyBits d N)^n ≤ N`. Neither the party count nor the test exponent enters
the definition of the key budget.
-/
namespace DPF.FortyNine

/-- Integer rounding permits exactly the coalitions of size at most 0.49 p. -/
def threshold (p : Nat) : Nat := 49 * p / 100

/-- A uniform upper bound on the number of bits held by any one party. -/
def keyBits (d N : Nat) : Nat := Main.limit (N^(d+2)) 1

private theorem gap {p S : Nat} (hp : 0 < p) (hS : 99 ≤ Size.U S) :
    2 * threshold p < p ∧
    2 * p ≤ (Size.U S + 1)^1 * (p - 2 * threshold p) := by
  unfold threshold
  constructor
  · omega
  · rw [Nat.pow_one]
    exact Nat.le_trans (show 2 * p ≤ 100 * (p - 2 * (49 * p / 100)) by omega)
      (Nat.mul_le_mul_right _ (by omega))

/-- The scale N can also support any smaller domain of size M. -/
private theorem scaled (d n : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      (keyBits d N)^n ≤ N ∧
      ∀ M p : Nat, M ≤ N → 1 ≤ p → p ≤ M^d →
        ∃ scheme : Scheme (Fin p) (Fin M × Bool) (Fin M),
          IsDPF (List.finRange p) (threshold p) (keyBits d N) scheme := by
  obtain ⟨S₀, main⟩ := RS.subpolynomial 1 (n * (d+2))
  refine ⟨max (max 2 S₀) (2^(2^99)), ?_⟩
  intro N hN
  have large : max 2 S₀ ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have two : 2 ≤ N := Nat.le_trans (Nat.le_max_left _ _) large
  have pos : 0 < N := by omega
  have room : N + 1 ≤ N^(d+2) := by
    calc
      N + 1 ≤ N * 2 := by omega
      _ ≤ N * N := Nat.mul_le_mul_left N two
      _ = N^2 := (Nat.pow_two _).symm
      _ ≤ N^(d+2) := Nat.pow_le_pow_right pos (by omega)
  have embed : N ≤ N^(d+2) := Nat.le_trans (Nat.le_succ N) room
  have enough : S₀ ≤ N^(d+2) :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) large) embed
  have scale : 99 ≤ Size.U (N^(d+2)) :=
    DigitBounds.large (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hN) embed)
  have applyMain (M p : Nat) (hm : M ≤ N) (hp : 1 ≤ p) (bound : p ≤ M^d) :=
    main (N^(d+2)) enough M p (threshold p)
      (Nat.le_trans (Nat.succ_le_succ hm) room)
      (Nat.le_trans (Nat.le_trans bound (Nat.pow_le_pow_left hm d))
        (Nat.pow_le_pow_right pos (by omega)))
      (gap hp scale).1 (gap hp scale).2
  constructor
  · have h := (applyMain N 1 (Nat.le_refl _) (Nat.le_refl _) (Nat.pow_pos pos)).1
    rw [Nat.pow_mul] at h
    exact Nat.le_of_not_lt fun e =>
      Nat.not_lt_of_ge h (Nat.pow_lt_pow_left e (by omega))
  · exact fun M p hm hp bound => (applyMain M p hm hp bound).2

/-- For each fixed polynomial degree d, the same key bound works for all
party counts in the stated range, including any growing sequence p(N). -/
theorem subpolynomial (d n : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      (keyBits d N)^n ≤ N ∧
      ∀ p : Nat, 1 ≤ p → p ≤ N^d →
        ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
          IsDPF (List.finRange p) (threshold p) (keyBits d N) scheme := by
  obtain ⟨N₀, h⟩ := scaled d n
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨bits, schemes⟩ := h N hN
  exact ⟨bits, fun p => schemes N p (Nat.le_refl _)⟩

/-- One subpolynomial budget b covers *every* domain size. For the
finitely many small domains, use the first available scale. -/
theorem family (d : Nat) :
    ∃ b : Nat → Nat,
      (∀ n : Nat, ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → (b N)^n ≤ N) ∧
      ∀ N p : Nat, 1 ≤ p → p ≤ N^d →
        ∃ scheme : Scheme (Fin p) (Fin N × Bool) (Fin N),
          IsDPF (List.finRange p) (threshold p) (b N) scheme := by
  obtain ⟨M, build⟩ := scaled d 1
  refine ⟨fun N => keyBits d (max M N), ?_, ?_⟩
  · intro n
    obtain ⟨N₀, h⟩ := subpolynomial d n
    refine ⟨max M N₀, ?_⟩
    intro N hN
    change (keyBits d (max M N))^n ≤ N
    rw [Nat.max_eq_right (Nat.le_trans (Nat.le_max_left _ _) hN : M ≤ N)]
    exact (h N (Nat.le_trans (Nat.le_max_right _ _) hN)).1
  · intro N p
    exact (build (max M N) (Nat.le_max_left _ _)).2 N p (Nat.le_max_right _ _)

/-- In particular the number of parties can equal the domain size. -/
theorem linear (n : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      (keyBits 1 N)^n ≤ N ∧
      ∃ scheme : Scheme (Fin N) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange N) (threshold N) (keyBits 1 N) scheme := by
  obtain ⟨N₀, h⟩ := subpolynomial 1 n
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  obtain ⟨bits, schemes⟩ := h N (Nat.le_trans (Nat.le_max_right _ _) hN)
  exact ⟨bits, schemes N (Nat.le_trans (Nat.le_max_left _ _) hN) (by simp)⟩

end DPF.FortyNine
