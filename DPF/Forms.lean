import DPF.Degree

namespace DPF.Coordinates
open DPF.Gate

variable {U V S : Type} {b : List (U → Bool)} {b' : List (V → Bool)}
variable {j d : Nat} {f g : U → Bool}

/-- 任务的单个输出比特。允许少于规定宽度的因子，其余因子补 1。 -/
inductive Form (b : List (U → Bool)) (d j : Nat) : (U → Bool) → Prop
  | term (l : List (U → Bool)) (len : l.length ≤ Shift.width j)
      (ok : ∀ g ∈ l, Poly b d g) : Form b d j (times l)
  | zero : Form b d j (fun _ => false)
  | add {f g : U → Bool} : Form b d j f → Form b d j g → Form b d j (fun u => f u ^^ g u)

abbrev Fits (b : List (U → Bool)) (j : Nat) (f : U → Bool) := Form b 3 j f

theorem Form.scale (a : Bool) (hf : Form b d j f) : Form b d j (fun u => a && f u) := by
  cases a <;> simp only [Bool.false_and, Bool.true_and]
  · exact .zero
  · exact hf

theorem Form.up (hf : Form b 2 j f) : Fits b j f := by
  induction hf with
  | term l len ok => exact .term _ len (fun g hg => (ok g hg).up (by decide))
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem Form.total {A : Type} (l : List A) (F : A → U → Bool)
    (h : ∀ a ∈ l, Form b d j (F a)) :
    Form b d j (fun u => Coordinates.total l (fun a => F a u)) := by
  induction l with
  | nil => exact .zero
  | cons i l ih =>
    exact .add (h i (by simp)) (ih (fun k hk => h k (List.mem_cons_of_mem i hk)))

theorem times_map (p : V → U) (l : List (U → Bool)) (v : V) :
    times (l.map (fun g v => g (p v))) v = times l (p v) := by
  induction l <;> simp_all [times]

theorem Poly.pull (p : V → U) (hp : ∀ g ∈ b, (fun v => g (p v)) ∈ b')
    (hf : Poly b d f) : Poly b' d (fun v => f (p v)) := by
  induction hf with
  | mon l len ok =>
    rw [show (fun v => times l (p v)) = times (l.map (fun g v => g (p v))) from
      funext fun v => (times_map p l v).symm]
    refine .mon _ (by simpa using len) ?_
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact hp g (ok g hg)
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem Form.pull (p : V → U) (hp : ∀ g ∈ b, (fun v => g (p v)) ∈ b')
    (hf : Form b d j f) : Form b' d j (fun v => f (p v)) := by
  induction hf with
  | term l len ok =>
    rw [show (fun v => times l (p v)) = times (l.map (fun g v => g (p v))) from
      funext fun v => (times_map p l v).symm]
    refine .term _ (by simpa using len) ?_
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (ok g hg).pull p hp
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem pow_le_width (j : Nat) : 2^j ≤ Shift.width j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Shift.width]
    omega

/-- 把掩码线性因子合并到第一个二次因子中。若乘积为空则只留掩码。 -/
theorem Form.mask (hg : Poly b 1 g) (hf : Form b 2 j f) :
    Fits b j (fun u => g u && f u) := by
  induction hf with
  | zero => simp only [Bool.and_false]; exact .zero
  | add _ _ ih il => simp only [Bool.and_xor_distrib_left]; exact .add ih il
  | term l len ok =>
    cases l with
    | nil =>
      simpa [times] using (Form.term (b := b) (d := 3) (j := j) [g]
        (by have h := pow_le_width j; have : 0 < 2^j := Nat.pow_pos (by decide); simp; omega)
        (by simpa using hg.up (show 1 ≤ 3 by decide)))
    | cons h l =>
      have e : (fun u => g u && times (h :: l) u) =
          times ((fun u => g u && h u) :: l) := by
        funext u
        simp [times, Bool.and_assoc]
      rw [e]
      refine .term _ len ?_
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hg.mul (ok h (by simp))
      · exact (ok a (List.mem_cons_of_mem h ha)).up (by decide)

/-- 线性因子按相邻两项分组。 -/
theorem pair_factors (l : List (U → Bool)) (ok : ∀ g ∈ l, Poly b 1 g)
    (n : Nat) (len : l.length = 2*n) :
    ∃ t : List (U → Bool), t.length = n ∧ (∀ g ∈ t, Poly b 2 g) ∧ times l = times t := by
  induction n generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], rfl, by simp, by rw [hl]⟩
  | succ n ih =>
    rcases l with _ | ⟨f,l⟩
    · simp at len
    rcases l with _ | ⟨g,l⟩
    · simp at len; omega
    obtain ⟨t, ht, hk, he⟩ := ih l
      (fun a ha => ok a (by simp [ha])) (by simp at len; omega)
    refine ⟨(fun u => f u && g u) :: t, by simp [ht], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (ok f (by simp)).mul (ok g (by simp))
      · exact hk a ha
    · funext u; simp [times, he, Bool.and_assoc]

theorem Form.paired (l : List (U → Bool)) (ok : ∀ g ∈ l, Poly b 1 g)
    (len : l.length = 2^(j+1)) : Form b 2 j (times l) := by
  obtain ⟨t, ht, hk, he⟩ := pair_factors l ok (2^j)
    (by rw [len, Nat.pow_succ, Nat.mul_comm])
  rw [he]
  exact .term _ (ht ▸ pow_le_width j) hk

/-- 用常量 true 将不足 width 的乘积补齐。 -/
def factors (l : List (U → Bool)) : Nat → U → Bool :=
  fun i => l[i]?.getD (fun _ => true)

theorem factors_poly (l : List (U → Bool)) (ok : ∀ g ∈ l, Poly b d g) (i : Nat) :
    Poly b d (factors l i) := by
  by_cases hi : i < l.length
  · simpa [factors, hi] using ok l[i] (List.getElem_mem hi)
  · simpa [factors, Nat.le_of_not_gt hi] using (Poly.one (b := b) (d := d))

theorem factors_mon (l : List (U → Bool)) (n : Nat) (len : l.length ≤ n) (u : U) :
    Shift.mon (List.range n) (fun i => factors l i u) = times l u := by
  have aux (a : List Nat) (z : Shift.Z) :
      Shift.mon (a.map Nat.succ) z = Shift.mon a (fun i => z (i+1)) := by
    induction a <;> simp_all [Shift.mon]
  induction n generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl]; rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, Shift.mon, aux]
    cases l with
    | nil =>
      change (true && Shift.mon (List.range n) (fun i => factors [] i u)) = _
      rw [ih [] (by simp), Bool.true_and]
    | cons a l =>
      change (a u && Shift.mon (List.range n) (fun i => factors l i u)) = _
      rw [ih l (by simpa using len)]
      rfl

end DPF.Coordinates
