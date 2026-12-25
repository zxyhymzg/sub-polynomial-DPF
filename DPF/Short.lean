import DPF.Growth
import DPF.RandomTree

/-!
使用短树。这里的 h 是覆盖参与方编号所需的比特数，实际树深是 4h+1。
定理对所有点函数位置和所有允许的串谋同时成立，无外部编码假设。
-/
namespace DPF.Direct
open Size

theorem short_at (p t N h : Nat) (ht : 2*t < p) (len : p ≤ 2^h)
    (fit : 2*(4*h+1) ≤ U N+6) :
    ∃ d : Scheme (Fin p) (Fin N × Bool) (Fin N),
      IsDPF (List.finRange p) t (price N (4*h+1)) d := by
  obtain ⟨tree,hd,safe⟩ := short_tree (List.finRange p) h t (by simpa) (by simpa)
    List.mem_finRange
  exact direct _ (List.nodup_finRange p) List.mem_finRange tree hd safe fit

theorem large_scale (q : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → 4 ≤ N ∧ q ≤ V N := by
  refine ⟨max 4 (2^(2^(2^q))), ?_⟩
  intro N hn
  have hS : 4 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hn
  have hbig : 2^(2^(2^q)) ≤ N := Nat.le_trans (Nat.le_max_right _ _) hn
  have hs' := (Nat.le_log2 (show N ≠ 0 by omega)).2 hbig
  have hq₁ : 0 < 2^q := Nat.pow_pos (by decide)
  have hq₂ : 0 < 2^(2^q) := Nat.pow_pos (by decide)
  have hu : 2^q ≤ U N := (Nat.le_log2 (show N.log2 ≠ 0 by omega)).2 hs'
  have hq := (Nat.le_log2 (show U N ≠ 0 by omega)).2 hu
  unfold V; omega

theorem overhead_short {n N k : Nat} (hs : 4 ≤ N) (hv : 4*(500*(120+4*n)+4) ≤ V N)
    (hk : 32*V N*k ≤ U N) : exponent (V N) (4*k+1) + n ≤ U N := by
  have e := cubic hv
  have p := (Size.scale hs).2.1
  have h₁ : 1 ≤ V N := by omega
  have h₂ : V N ≤ V N*V N := by simpa using Nat.mul_le_mul_left (V N) h₁
  have h₃ : V N*V N ≤ V N*V N*V N := by simpa using Nat.mul_le_mul_left (V N*V N) h₁
  have h₄ : 4*n ≤ 4*n*(V N*V N*V N) := by
    simpa using Nat.mul_le_mul_left (4*n) (show 1 ≤ V N*V N*V N by omega)
  rw [Nat.add_mul 120 _] at e
  have h₅ : 4*k*(4*(V N+2)+7) ≤ 24*V N*k := by
    calc
      _ ≤ 4*k*(6*V N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [show 24 = 4*6 by decide]; ac_rfl
  rw [Nat.mul_assoc 24] at h₅
  rw [Nat.mul_assoc 32] at hk
  unfold exponent
  rw [Nat.add_mul (4*k) 1, Nat.one_mul]
  omega

def maxParties (N : Nat) := 2^(U N / (32*V N))

/-- 完全量化的次多项式定理，覆盖严格诚实多数的临界比例。
    同一个密钥上界适用于区间内任意 p,t，并且与指数检验参数 n 无关。 -/
theorem subpolynomial (n : Nat) :
    ∃ N₀, ∀ N : Nat, N₀ ≤ N →
      let b := price N (4*(U N / (32*V N))+1)
      b^n ≤ N ∧ ∀ p t, 2*t < p → p ≤ maxParties N →
        ∃ d : Scheme (Fin p) (Fin N × Bool) (Fin N),
          IsDPF (List.finRange p) t b d := by
  obtain ⟨N₀, h⟩ := large_scale (4*(500*(120+4*n)+4))
  refine ⟨N₀, ?_⟩
  intro N hn
  obtain ⟨hs,hv⟩ := h N hn
  have ek := Nat.mul_div_le (U N) (32*V N)
  obtain ⟨fit, bound⟩ := overhead hs (overhead_short hs hv ek)
  exact ⟨bound, fun p t ht len => short_at p t N _ ht len fit⟩

/-- 在原定理的较小参与方范围内保留更短的双指数上界。 -/
theorem quadratic (C : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → ∀ p t : Nat, 2*t < p → p ≤ (U N+1)^C →
      ∃ d : Scheme (Fin p) (Fin N × Bool) (Fin N),
        IsDPF (List.finRange p) t (2^(2^((11+19*(4*C+5))*(V N*V N)))) d := by
  obtain ⟨N₀,h⟩ := ratio (4*C+5) 1
  refine ⟨max 4 N₀, ?_⟩
  intro N hn p t ht hp
  have hs := Nat.le_trans (Nat.le_max_left _ _) hn
  let z := 4*(C*V N+1)+1
  have hv : 1 ≤ V N := by unfold V; omega
  have h₀ : V N ≤ V N*V N := by simpa using Nat.mul_le_mul_left (V N) hv
  have hz : z ≤ (4*C+5)*V N := by
    unfold z; rw [Nat.add_mul (4*C) 5, Nat.mul_assoc 4]; omega
  have hj := h N (Nat.le_trans (Nat.le_max_right _ _) hn) z
    (Nat.le_trans hz (Nat.mul_le_mul_left _ h₀))
  obtain ⟨d, u,c,s,k⟩ := short_at p t N _ ht (Nat.le_trans (Nat.le_succ _) (scale_parties hs hp)) hj.1
  refine ⟨d,u,c,s,fun i => (k i).more (Nat.le_trans (price_bound N z) ?_)⟩
  have hc : z*(4*(V N+2)+7) ≤ 19*(4*C+5)*(V N*V N) := by
    calc
      _ ≤ (4*C+5)*V N*(19*V N) := Nat.mul_le_mul hz (by omega)
      _ = _ := by ac_rfl
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent
  rw [Nat.add_mul 11 _]
  omega

end DPF.Direct
