import DPF.TimeMain
import DPF.Batch
import DPF.FortyNine

/-!
# Perfect DPFs with polynomial online time

For fixed k the same key budget works simultaneously for all 1 ≤ p ≤ N^k.
A public collection of Boolean formulas is fixed for each size and party
count. Its size, the random tape, full key generation and local evaluation
are all polynomially bounded. This is a nonuniform time statement.
-/
namespace DPF.Time

def bits (k N : Nat) := (cap (N^(k+2)))^2

/-- Also allow a smaller domain M. This will let us handle every finite
exception using the first sufficiently large scale. -/
private theorem scaled (k n : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      (bits k N)^n ≤ N ∧
      ∀ M p : Nat, M ≤ N → 1 ≤ p → p ≤ M^k →
        RunsIn M p (FortyNine.threshold p) (bits k N) (N^((k+2)*14)) := by
  obtain ⟨s₀, run⟩ := at_scale
  obtain ⟨s₁, small⟩ := subpolynomial 0 2
  obtain ⟨s₂, test⟩ := subpolynomial 0 (2*(n*(k+2)))
  obtain ⟨s₃, big⟩ := spare 99
  refine ⟨max (max 4 s₃) (max s₀ (max s₁ s₂)), ?_⟩
  intro N hN
  let S := N^(k+2)
  have four : 4 ≤ N := by omega
  have pos : 0 < N := by omega
  have room : N+1 ≤ S := by
    calc
      N+1 ≤ N*2 := by omega
      _ ≤ N*N := Nat.mul_le_mul_left _ (by omega)
      _ = N^2 := (Nat.pow_two _).symm
      _ ≤ S := Nat.pow_le_pow_right pos (by omega)
  have embed : N ≤ S := by omega
  have scale : 99 ≤ Size.U S := by
    have hv : 1 ≤ Size.V S := by unfold Size.V; omega
    have posV := Nat.mul_le_mul hv hv
    have bigU := (big S (by omega)).2
    omega
  have hb : bits k N ≤ S := by
    change (cap S)^2 ≤ S
    simpa only [Nat.zero_mul,Nat.zero_add] using small S (by omega)
  constructor
  · have bound : ((bits k N)^n)^(k+2) ≤ S := by
      unfold bits
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      simpa only [Nat.zero_mul,Nat.zero_add] using test S (by omega)
    exact Nat.le_of_not_lt fun e =>
      Nat.not_lt_of_ge bound (Nat.pow_lt_pow_left e (by omega))
  · intro M p hm hp hpn
    have le : p ≤ S := Nat.le_trans (Nat.le_trans hpn (Nat.pow_le_pow_left hm k))
      (Nat.pow_le_pow_right pos (by omega))
    obtain ⟨strict, slack⟩ := FortyNine.gap hp scale
    rw [Nat.pow_mul N (k+2) 14]
    exact batch (Nat.le_trans hm embed) le hb (by omega)
      (run S (by omega) M p _ (by omega) le strict slack)

/-- Polynomially many parties, 49 percent corruption, subpolynomial keys
and polynomial online work with polynomial-size public formulas. -/
theorem polynomial (k n : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      (bits k N)^n ≤ N ∧
      ∀ p : Nat, 1 ≤ p → p ≤ N^k →
        RunsIn N p (FortyNine.threshold p) (bits k N) (N^((k+2)*14)) := by
  obtain ⟨N₀,h⟩ := scaled k n
  exact ⟨N₀,fun N hN => ⟨(h N hN).1, fun p => (h N hN).2 N p (Nat.le_refl _)⟩⟩

/-- The same guarantees for every N. The cutoff M depends only on k. -/
theorem family (k : Nat) :
    ∃ (b : Nat → Nat) (M : Nat),
      (∀ n : Nat, ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → (b N)^n ≤ N) ∧
      ∀ N p : Nat, 1 ≤ p → p ≤ N^k →
        RunsIn N p (FortyNine.threshold p) (b N) ((max M N)^((k+2)*14)) := by
  obtain ⟨M,build⟩ := scaled k 1
  refine ⟨fun N => bits k (max M N), M, ?_, ?_⟩
  · intro n
    obtain ⟨N₀,h⟩ := polynomial k n
    refine ⟨max M N₀, ?_⟩
    intro N hN
    change (bits k (max M N))^n ≤ N
    rw [Nat.max_eq_right (show M ≤ N by omega)]
    exact (h N (by omega)).1
  · intro N p
    exact (build (max M N) (Nat.le_max_left _ _)).2 N p (Nat.le_max_right _ _)

end DPF.Time
