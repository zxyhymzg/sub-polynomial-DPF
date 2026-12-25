import DPF.Compiler

/-!
# 由两个取值不同的参与方构造阈值树

当 a 为假、b 为真时，把 a 放在多数节点的第一位得到 AND，把 b 放在
第一位得到 OR。把列表平分后，对所有可能的左侧门槛取平衡 OR。
反向的锚点取值由自对偶性处理。这里没有向 Layout 添加任何常数叶子。
-/
namespace DPF

namespace Threshold
variable {P : Type}

/-- 一个带锚点的二输入逻辑门。 -/
def gate (a : P) (l r : Layout P) : Layout P :=
  .node (fun i => if i.val = 0 then .leaf a else if i.val = 1 then l else r)

theorem gate_value (a : P) (l r : Layout P) (B : P → Bool) :
    (gate a l r).bad B = major (B a) (l.bad B) (r.bad B) := rfl

theorem gate_depth (a : P) {l r : Layout P} {d : Nat}
    (hl : l.fitsDepth d) (hr : r.fitsDepth d) :
    (gate a l r).fitsDepth (d+1) := by
  intro i
  by_cases h : i.val = 0
  · simp only [h, ↓reduceIte, Layout.fitsDepth]
  · by_cases h' : i.val = 1
    · simpa only [h', Nat.one_ne_zero, ↓reduceIte] using hl
    · simpa only [h, h', ↓reduceIte] using hr

theorem gate_and (a : P) (l r : Layout P) (B : P → Bool) (ha : B a = false) :
    (gate a l r).bad B = true ↔ l.bad B = true ∧ r.bad B = true := by
  rw [gate_value, ha]
  cases l.bad B <;> cases r.bad B <;> decide

theorem gate_or (b : P) (l r : Layout P) (B : P → Bool) (hb : B b = true) :
    (gate b l r).bad B = true ↔ l.bad B = true ∨ r.bad B = true := by
  rw [gate_value, hb]
  cases l.bad B <;> cases r.bad B <;> decide

/-- 将 0 至 2^h-1 编号的子树按平衡二叉树取 OR。 -/
def balanced (b : P) : Nat → (Nat → Layout P) → Layout P
  | 0, g => g 0
  | h+1, g => gate b (balanced b h g) (balanced b h (fun i => g (i+2^h)))

theorem balanced_depth (b : P) (h d : Nat) (g : Nat → Layout P)
    (hg : ∀ i, (g i).fitsDepth d) : (balanced b h g).fitsDepth (d+h) := by
  induction h generalizing g with
  | zero => exact hg 0
  | succ h ih =>
    exact gate_depth b (ih g hg) (ih (fun i => g (i+2^h)) (fun i => hg _))

theorem balanced_or (b : P) (h : Nat) (g : Nat → Layout P) (B : P → Bool)
    (hb : B b = true) :
    (balanced b h g).bad B = true ↔ ∃ i < 2^h, (g i).bad B = true := by
  induction h generalizing g with
  | zero => simp [balanced]
  | succ h ih =>
    rw [balanced, gate_or b _ _ B hb, ih, ih, Nat.pow_succ]
    constructor
    · rintro (⟨i,hi,t⟩ | ⟨i,hi,t⟩)
      · exact ⟨i, by omega, t⟩
      · exact ⟨i+2^h, by omega, t⟩
    · rintro ⟨i,hi,t⟩
      by_cases hlt : i < 2^h
      · exact .inl ⟨i,hlt,t⟩
      · exact .inr ⟨i-2^h, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact t⟩

/-- 右侧门槛使用 Nat 减法，左侧达到 k 时右侧门槛自动为零。 -/
def count (a b : P) : Nat → List P → Nat → Layout P
  | 0, ps, k => .leaf (if k = 0 then b else if k = 1 then ps.headD a else a)
  | h+1, ps, k =>
    balanced b (h+1) (fun i =>
      gate a (count a b h (ps.take (2^h)) i) (count a b h (ps.drop (2^h)) (k-i)))

theorem depth_mono (t : Layout P) {d e : Nat} (hd : t.fitsDepth d) (hle : d ≤ e) :
    t.fitsDepth e := by
  induction t generalizing d e with
  | leaf p => trivial
  | node c ih =>
    cases d with
    | zero => exact False.elim hd
    | succ d =>
      cases e with
      | zero => omega
      | succ e => exact fun i => ih i (hd i) (by omega)

theorem count_depth (a b : P) (h : Nat) (ps : List P) (k : Nat) :
    (count a b h ps k).fitsDepth ((h+3)^2) := by
  induction h generalizing ps k with
  | zero => trivial
  | succ h ih =>
    rw [count]
    refine depth_mono _ (balanced_depth b (h+1) ((h+3)^2+1) _ ?_) ?_
    · intro i
      exact gate_depth a (ih _ _) (ih _ _)
    · rw [Nat.add_right_comm h 1 3, Nat.pow_two (h+3+1), Nat.add_mul,
        Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.pow_two]
      omega

private theorem base (a b : P) (ps : List P) (k : Nat) (B : P → Bool)
    (ha : B a = false) (hb : B b = true) (len : ps.length ≤ 1) :
    (count a b 0 ps k).bad B = true ↔ k ≤ (ps.filter B).length := by
  have h := List.length_filter_le B ps
  by_cases hk : k = 0
  · simp [count, hk, Layout.bad, hb]
  by_cases hk' : k = 1
  · subst k
    rcases ps with _ | ⟨x,ps⟩
    · simp [count, Layout.bad, ha]
    have : ps = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at len; omega)
    subst ps
    cases hx : B x <;> simp [count, Layout.bad, hx]
  · simp [count, Layout.bad, hk, hk', ha]; omega

theorem count_correct (a b : P) (h : Nat) (ps : List P) (k : Nat) (B : P → Bool)
    (ha : B a = false) (hb : B b = true) (len : ps.length ≤ 2^h) :
    (count a b h ps k).bad B = true ↔ k ≤ (ps.filter B).length := by
  induction h generalizing ps k with
  | zero => exact base a b ps k B ha hb len
  | succ h ih =>
    rw [Nat.pow_succ] at len
    have hl : (ps.take (2^h)).length ≤ 2^h := by rw [List.length_take]; omega
    have hr : (ps.drop (2^h)).length ≤ 2^h := by rw [List.length_drop]; omega
    have split : (ps.filter B).length =
        ((ps.take (2^h)).filter B).length + ((ps.drop (2^h)).filter B).length := by
      rw [← List.length_append, ← List.filter_append, List.take_append_drop]
    rw [count, balanced_or b _ _ B hb, split]
    constructor
    · rintro ⟨i, _, hv⟩
      rw [gate_and a _ _ B ha, ih _ _ hl, ih _ _ hr] at hv
      omega
    · intro hv
      have hm := List.length_filter_le B (ps.take (2^h))
      refine ⟨((ps.take (2^h)).filter B).length, ?_, ?_⟩
      · rw [Nat.pow_succ]; have hpos : 0 < 2^h := Nat.pow_pos (by decide); omega
      · rw [gate_and a _ _ B ha, ih _ _ hl, ih _ _ hr]
        omega

theorem bad_flip (t : Layout P) (B : P → Bool) :
    t.bad (fun i => !(B i)) = !(t.bad B) := by
  induction t with
  | leaf p => rfl
  | node c ih =>
    rw [Layout.bad, Layout.bad, ih, ih, ih]
    exact (by decide : ∀ x y z : Bool, major (!x) (!y) (!z) = !(major x y z)) _ _ _

theorem complement (ps : List P) (B : P → Bool) :
    (ps.filter B).length + (ps.filter (fun i => !(B i))).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    cases h : B x <;> simp [h] <;> omega

end Threshold

/-- 奇数个输入的严格多数函数是自对偶的。锚点只要求取值不同。 -/
theorem anchored_threshold {P : Type} (ps : List P) (h : Nat) (len : ps.length ≤ 2^h)
    (odd : ps.length % 2 = 1) (a b : P) :
    ∃ t : Layout P, t.fitsDepth ((h+3)^2) ∧ ∀ B : P → Bool, B a ≠ B b →
      (t.bad B = true ↔ ps.length < 2 * (ps.filter B).length) := by
  let k := ps.length / 2 + 1
  refine ⟨Threshold.count a b h ps k, Threshold.count_depth _ _ _ _ _, ?_⟩
  intro B diff
  by_cases ha : B a = false
  · have hb : B b = true := by cases he : B b <;> simp_all
    rw [Threshold.count_correct a b h ps k B ha hb len]
    unfold k; omega
  · have hb : B b = false := by cases he : B b <;> simp_all
    have t := Threshold.count_correct a b h ps k (fun i => !(B i))
      (by simp [ha]) (by simp [hb]) len
    rw [Threshold.bad_flip, Bool.not_eq_true'] at t
    have s := Threshold.complement ps B
    unfold k at *
    cases e : (Threshold.count a b h ps (ps.length/2+1)).bad B <;> simp [e] at t ⊢ <;> omega

end DPF
