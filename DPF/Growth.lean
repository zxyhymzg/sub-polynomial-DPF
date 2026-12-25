import DPF.Direct
import DPF.Majority

/-!
完全不需要代数几何码的分支。先实现精确的奇数多数函数。
参与方数为偶数时，将一名参与方在多数公式中多用一次。
因 t < p/2，额外的一票不可能使串谋集合占多数。
-/
namespace DPF.Direct
open Size

def treeDepth (k : Nat) := (k+3)^2 + 2*k

theorem allParties (p t k : Nat) (h : 2*t < p) (hk : p+1 ≤ 2^k) :
    ∃ tree : DPF.Layout (Fin p), tree.fitsDepth (treeDepth k) ∧
      ∀ B : Fin p → Bool, ((List.finRange p).filter B).length ≤ t → tree.bad B = false := by
  let a : Fin p := ⟨0, by omega⟩
  let xs := List.finRange p
  let ps := if p % 2 = 1 then xs else a :: xs
  have e : xs.length = p := List.length_finRange
  have hlen : ps.length ≤ 2^k := by unfold ps; split <;> simp [e] <;> omega
  have odd : ps.length % 2 = 1 := by unfold ps; split <;> simp [e] <;> omega
  have full : ∀ i, i ∈ ps := by
    intro i; unfold ps xs; split <;> simp
  obtain ⟨z,hz,ev⟩ := majority_tree ps k hlen odd full
  refine ⟨z,hz,?_⟩
  intro B hB
  change (xs.filter B).length ≤ t at hB
  have low : 2*(ps.filter B).length ≤ ps.length := by
    unfold ps
    split
    · omega
    · cases he : B a <;> simp [he,e] <;> omega
  have ex := ev B
  cases he : z.bad B with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge low (ex.mp he))

theorem exact_tree (p t N k : Nat) (h : 2*t < p) (hk : p+1 ≤ 2^k)
    (size : 2*treeDepth k ≤ U N + 6) :
    ∃ d : Scheme (Fin p) (Fin N × Bool) (Fin N),
      IsDPF (List.finRange p) t (price N (treeDepth k)) d := by
  obtain ⟨tree,d,safe⟩ := allParties p t k h hk
  exact direct (List.finRange p) (List.nodup_finRange p) List.mem_finRange tree d safe size

theorem scale_parties {p N C : Nat} (hs : 4 ≤ N) (hp : p ≤ (U N+1)^C) :
    p+1 ≤ 2^(C * V N+1) := by
  have h₁ : U N + 1 ≤ 2^(V N) := by have := (Size.scale hs).2.2; omega
  have h₂ := Nat.le_trans hp (Nat.pow_le_pow_left h₁ C)
  rw [← Nat.pow_mul, Nat.mul_comm (V N) C] at h₂
  have h₃ : 1 ≤ 2^(C*V N) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ _ (C*V N)]
  omega

theorem polynomial_depth {v : Nat} (hv : 1 ≤ v) (C : Nat) :
    treeDepth (C*v+1) ≤ ((C+4)^2 + 2*(C+1))*(v*v) := by
  have h : C*v+1+3 ≤ (C+4)*v := by rw [Nat.add_mul]; omega
  have h₁ := Nat.pow_le_pow_left h 2
  rw [Nat.pow_two ((C+4)*v), Nat.mul_mul_mul_comm (C+4) v (C+4) v,
      ← Nat.pow_two (C+4)] at h₁
  have h₂ : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  have h₃ := Nat.mul_le_mul_left (C+1) h₂
  rw [Nat.add_mul C 1 v, Nat.one_mul] at h₃
  unfold treeDepth
  rw [Nat.add_mul _ _ (v*v), Nat.mul_assoc 2]
  omega

/-- 不要求 p 是常数。量词对全部 p,t 同时成立，阈值可达 p=2t+1。 -/
theorem growing (C n : Nat) :
    ∃ N₀ : Nat, ∀ N, N₀ ≤ N → ∀ p t : Nat, 2*t < p → p ≤ (U N+1)^C →
      ∃ (b : Nat) (d : Scheme (Fin p) (Fin N × Bool) (Fin N)),
        IsDPF (List.finRange p) t b d ∧ b^n ≤ N := by
  obtain ⟨N₀,h⟩ := ratio ((C+4)^2 + 2*(C+1)) n
  refine ⟨max 4 N₀, ?_⟩
  intro N hn p t ht hp
  have hs := Nat.le_trans (Nat.le_max_left _ _) hn
  have hv : 1 ≤ V N := by unfold V; omega
  obtain ⟨depth, small⟩ := h N (Nat.le_trans (Nat.le_max_right _ _) hn)
    _ (polynomial_depth hv C)
  obtain ⟨d, hd⟩ := exact_tree p t N _ ht (scale_parties hs hp) depth
  exact ⟨_,d,hd,small⟩

end DPF.Direct
