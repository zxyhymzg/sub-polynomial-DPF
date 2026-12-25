import DPF.Entry
import DPF.Closure

/-!
从有界次数的任务出发，选择所有节点所需的公开函数，得到可以执行
Gen 和 Eval 的方案。这个存在性证明不用任何关于分解是否可行的假设。
-/
namespace DPF
open Gate

variable {P U X A D M : Type} [DecidableEq P]

/-- 最大根到叶深度至多 h。这里允许五方的非等深树。 -/
def Layout.fitsDepth : Layout P → Nat → Prop
  | .leaf _, _ => True
  | .node _, 0 => False
  | .node c, h+1 => ∀ i, (c i).fitsDepth h

omit [DecidableEq P] in
theorem Layout.depth_of_level (t : Layout P) (h : Nat) (e : t.level h) :
    t.fitsDepth h := by
  induction t generalizing h with
  | leaf p => simp [fitsDepth]
  | node c ih =>
    obtain ⟨k,rfl,hk⟩ := e
    exact fun i => ih i k (hk i)

theorem boundedPlan {t : Layout P} {j v e h : Nat} {f : U → X → Bool}
    (b : List (U → Bool)) (sep : Separates b)
    (hf : ∀ x, Coordinates.Fits b j (fun u => f u x))
    (depth : t.fitsDepth h) (hj : 2*h ≤ j) (hv : j+1 ≤ 2^v)
    (size : Size.Bound b.length e) :
    ∃ plan : Plan P X U f t, Uniform plan.compile.Coins ∧
      ∀ p, Pack (plan.compile.Key p) (t.load p * Price v e h) := by
  induction t generalizing U j h e with
  | leaf q =>
    refine ⟨.leaf q, Uniform.unit, ?_⟩
    intro p
    apply (Pack.leaf b sep p q).more
    have hprice : b.length + 1 ≤ Price v e h :=
      size.mono (Nat.le_refl _) (Nat.le_add_right _ _)
    by_cases eq : p = q <;> simp [Layout.load, eq] <;> omega
  | node c ih =>
    cases h with
    | zero => exact False.elim depth
    | succ h =>
      obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
      obtain ⟨H,hl⟩ := hasIdentity (k+2)
      obtain ⟨H',hl'⟩ := hasIdentity (k+1)
      obtain ⟨a,b',hf',hs',⟨is,hi⟩,⟨js,hj'⟩,⟨ks,hk⟩,hlen⟩ :=
        Coordinates.step_exists (f := f) H H' hl hl' hf
      have newSize := (Size.step_bound size hv).mono hlen (Nat.le_refl _)
      have children := fun i => ih i (f := a.child) b' hs' hf'
        (h := h) (depth i) (by omega) (by omega) newSize
      let sub := fun i => (children i).choose
      refine ⟨.node a sub, ?_, ?_⟩
      · exact (Uniform.tape (Uniform.bits is hi) (Uniform.bits js hj')
          (Uniform.bits ks hk)).pair (Uniform.bundle roles roles_all
            (T := fun i => (sub i).compile.Coins)
            (fun i => (children i).choose_spec.1))
      · intro p
        rw [price_succ, Layout.load, ← budget_scale]
        exact Pack.combine roles roles_all (T := fun i => (sub i).compile.Key p)
          _ (fun i => (children i).choose_spec.2 p)

/-- 把任意大小的数字判等任务编译到完整的隐私树。 -/
theorem digitsPlan [DecidableEq M] (d : Digits U X D M)
    {j v h : Nat} (t : Layout P) (ht : t.fitsDepth h)
    (w : d.order.length ≤ Shift.width j) (a : d.alphabet.length ≤ 2^(j^3))
    (hj : 2*h ≤ j) (hv : j+1 ≤ 2^v) :
    ∃ plan : Plan P X U d.equal t, Uniform plan.compile.Coins ∧
      ∀ p, Pack (plan.compile.Key p) (t.load p * Price v (3*v+1) h) := by
  have init : Size.Bound d.coords.length (3*v+1) := by
    rw [d.length]
    exact block_bound w a hv
  exact boundedPlan _ d.separates (d.fits w) ht hj hv init

theorem selectPlan [DecidableEq (Bits A)] (is : List A) (hi : ∀ i, i ∈ is)
    {j v h : Nat} (t : Layout P) (ht : t.fitsDepth h)
    (w : is.length ≤ Shift.width j) (hj : 2*h ≤ j) (hj' : 1 ≤ j) (hv : j+1 ≤ 2^v) :
    ∃ plan : Plan P (Bits A) (Bits A) select t, Uniform plan.compile.Coins ∧
      ∀ p, Pack (plan.compile.Key p) (t.load p * Price v (3*v+1) h) := by
  rw [← plain_eq is hi]
  exact digitsPlan (plain is hi) t ht w
    (Nat.pow_le_pow_right (n := 2) (by decide)
        (show 1 ≤ j^3 from Nat.pow_pos hj')) hj hv

end DPF
