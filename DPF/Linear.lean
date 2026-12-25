import DPF.Core
import DPF.Gate

/-!
外层只需要特征 2 上的两个线性代数事实。把域元素拆成比特。
不使用矩阵秩或维数的外部公理，直接构造消元所需的线性组合。
-/
namespace DPF.Linear
open Gate

variable {I R : Type}

def Additive (f : Bits R → Bool) : Prop := ∀ a b, f (add a b) = Bool.xor (f a) (f b)

/-- 若所有观测同时为零就能推出目标位为零，则目标位是若干观测的 XOR。 -/
theorem recover (test : I → Bits R → Bool) (ht : ∀ i, Additive (test i))
    (ls : List I) (g : Bits R → Bool) (hg : Additive g)
    (ker : ∀ v, (∀ i ∈ ls, test i v = false) → g v = false) :
    ∃ js : List I, (∀ i ∈ js, i ∈ ls) ∧ ∀ v, total js (fun i => test i v) = g v := by
  induction ls generalizing g with
  | nil =>
    exact ⟨[], by simp, fun v => (ker v (by simp)).symm⟩
  | cons i l ih =>
    by_cases h : ∀ v, (∀ j ∈ l, test j v = false) → g v = false
    · obtain ⟨js, sj, hj⟩ := ih g hg h
      exact ⟨js, fun j hj' => List.mem_cons_of_mem i (sj j hj'), hj⟩
    · simp only [Classical.not_forall] at h
      obtain ⟨v, hv, gv⟩ := h
      have ti : test i v = true := by
        cases hi : test i v
        · exact False.elim (gv (ker v (by simp [hi]; exact hv)))
        · rfl
      have e : g v = true := by cases hh : g v <;> simp_all
      let g' := fun w => Bool.xor (test i w) (g w)
      have ha : Additive g' := by
        intro a b
        simp only [g', ht i a b, hg a b]
        cases test i a <;> cases test i b <;> cases g a <;> cases g b <;> rfl
      have hk : ∀ w, (∀ j ∈ l, test j w = false) → g' w = false := by
        intro w hw
        cases hi : test i w with
        | false => simp [g', hi, ker w (by simp [hi]; exact hw)]
        | true =>
          have aux : g (add w v) = false := by
            apply ker
            intro j hj
            rw [ht j]
            rcases List.mem_cons.mp hj with rfl | h
            · simp [hi, ti]
            · simp [hw j h, hv j h]
          rw [hg, e] at aux
          cases h : g w <;> simp_all [g']
      obtain ⟨js, sj, hj⟩ := ih g' ha hk
      refine ⟨i :: js, ?_, ?_⟩
      · intro j h
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (sj j h)
      · intro v
        rw [total_cons, hj]
        simp [g']

/-- 不存在一个位置的观测是其他位置的线性组合。 -/
def Independent (test : I → Bits R → Bool) (ids : List I) : Prop :=
  ∀ i ∈ ids, ∀ js : List I, (∀ j ∈ js, j ∈ ids ∧ j ≠ i) →
    ¬ ∀ v, total js (fun j => test j v) = test i v

theorem pivots (test : I → Bits R → Bool) (ht : ∀ i, Additive (test i))
    (ls : List I) (h : Independent test ls) (i : I) (hi : i ∈ ls) :
    ∃ v, test i v = true ∧ ∀ j ∈ ls, j ≠ i → test j v = false := by
  classical
  by_cases ex : ∃ v, test i v = true ∧ ∀ j ∈ ls, j ≠ i → test j v = false
  · exact ex
  · have ker : ∀ v, (∀ j ∈ ls.filter (fun j => decide (j ≠ i)), test j v = false) →
        test i v = false := by
      intro v hv
      cases e : test i v
      · rfl
      · exact False.elim (ex ⟨v,e,fun j hj ne => hv j (by simp [hj, ne])⟩)
    obtain ⟨js, sub, a⟩ := recover test ht _ (test i) (ht i) ker
    exact False.elim (h i hi js (by simpa using sub) a)

/-- 用主元逐个设置指定的输出坐标。列表允许重复。 -/
theorem solve (test : I → Bits R → Bool) (ht : ∀ i, Additive (test i))
    (ls : List I) (h : Independent test ls) (target : I → Bool) :
    ∃ v, ∀ i ∈ ls, test i v = target i := by
  suffices ∀ js : List I, (∀ i ∈ js, i ∈ ls) → ∃ v, ∀ i ∈ js, test i v = target i from
    this ls (fun i hi => hi)
  intro js
  induction js with
  | nil => exact fun _ => ⟨zero, by simp⟩
  | cons i js ih =>
    intro s
    obtain ⟨v, hv⟩ := ih (fun j hj => s j (List.mem_cons_of_mem _ hj))
    by_cases e : test i v = target i
    · exact ⟨v, by simp [e]; exact hv⟩
    · obtain ⟨w, hw, hz⟩ := pivots test ht ls h i (s i (by simp))
      refine ⟨add v w, ?_⟩
      intro j hj
      rw [ht]
      by_cases eq : j = i
      · subst j
        rw [hw]
        cases h₁ : test i v <;> cases h₂ : target i <;> simp_all
      · have hj' : j ∈ js := (List.mem_cons.mp hj).resolve_left eq
        rw [hz j (s j hj) eq, hv j hj', Bool.xor_false]

end DPF.Linear
