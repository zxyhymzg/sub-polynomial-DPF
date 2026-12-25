import DPF.Closure
import DPF.ShiftCompact

/-!
# 计算递归中的乘积项数

Terms b d j n f 表示 f 是至多 n 项的 XOR，每项是至多 width j 个
d 次因子的乘积。每项内部的低次多项式可由 Poly.coefficients 表成有限
坐标上的内积。这里约束的是表示长度，不涉及程序执行模型。
-/
namespace DPF.Coordinates
open DPF.Gate

variable {U V X : Type} {b : List (U → Bool)} {b' : List (V → Bool)}
variable {d j n m : Nat} {f g : U → Bool}

inductive Terms (b : List (U → Bool)) (d j : Nat) : Nat → (U → Bool) → Prop
  | term (l : List (U → Bool)) (len : l.length ≤ Shift.width j)
      (ok : ∀ g ∈ l, Poly b d g) : Terms b d j 1 (times l)
  | zero {n : Nat} : Terms b d j n (fun _ => false)
  | add {n m : Nat} {f g : U → Bool} :
      Terms b d j n f → Terms b d j m g → Terms b d j (n+m) (fun u => f u ^^ g u)

theorem Terms.form (h : Terms b d j n f) : Form b d j f := by
  induction h with
  | term l len ok => exact .term l len ok
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem Terms.more (h : Terms b d j n f) (hm : n ≤ m) : Terms b d j m f := by
  have e : Terms b d j (n+(m-n)) (fun u => f u ^^ false) :=
    h.add (.zero (n:=m-n))
  simpa only [Nat.add_sub_of_le hm, Bool.xor_false] using e

theorem Terms.up (h : Terms b 2 j n f) : Terms b 3 j n f := by
  induction h with
  | term l len ok => exact .term l len (fun a ha => (ok a ha).up (by decide))
  | zero => exact .zero
  | add _ _ ih il => exact .add ih il

theorem Terms.total {A : Type} (l : List A) (F : A → U → Bool)
    (h : ∀ a ∈ l, Terms b d j n (F a)) :
    Terms b d j (l.length * n) (fun u => Coordinates.total l (fun a => F a u)) := by
  induction l with
  | nil => exact .zero
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact .add (h i (by simp)) (ih (fun k hk => h k (List.mem_cons_of_mem i hk)))

theorem Terms.pull (p : V → U) (hp : ∀ g ∈ b, (fun v => g (p v)) ∈ b')
    (hf : Terms b d j n f) : Terms b' d j n (fun v => f (p v)) := by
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

theorem Terms.mask (hg : Poly b 1 g) (hf : Terms b 2 j n f) :
    Terms b 3 j n (fun u => g u && f u) := by
  induction hf with
  | zero => simp only [Bool.and_false]; exact .zero
  | add _ _ ih il => simp only [Bool.and_xor_distrib_left]; exact .add ih il
  | term l len ok =>
    cases l with
    | nil =>
      simpa [times] using (Terms.term (b := b) (d := 3) (j := j) [g]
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

theorem row_terms (h : Identity (j+1))
    (theta : Bits (Q b (j+1)) → Shift.Y)
    (lin : ∀ i, Poly (vars b (j+1)) 1 (fun q => theta q i))
    (D : Shift.Term → Bits (C b (j+1))) (s : C b (j+1)) :
    Terms (vars b (j+1)) 2 j h.poly.length
      (fun q => transpose h.formula.tags D (h.formula.coeff (theta q)) s) := by
  have base : ∀ t ∈ h.poly, Terms (vars b (j+1)) 2 j 1
      (fun q => D t s && Shift.prodY t.2 (theta q)) := by
    intro t ht
    cases e : D t s
    · simp only [Bool.false_and]; exact .zero
    simp only [Bool.true_and]
    rw [prod_as_times]
    obtain ⟨ts, len, ok, f⟩ := pair_factors (b:=vars b (j+1))
      (t.2.map (fun i q => theta q i))
      (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact lin i) (2^j)
      (by rw [List.length_map, (h.valid t ht).2.1, Nat.pow_succ, Nat.mul_comm])
    rw [f]
    exact .term ts (len ▸ pow_le_width j) ok
  have ht := Terms.total h.poly (fun t q => D t s && Shift.prodY t.2 (theta q)) base
  rw [Nat.mul_one] at ht
  exact ht

/-- 取式 (3) 中单个乘积所用的相同矩阵。每个输出坐标至多 |H| 项。 -/
theorem term_split (h : Identity (j+1))
    (l : h.l = List.range (Shift.width (j+1)))
    (t : List (U → Bool)) (len : t.length ≤ Shift.width (j+1))
    (ok : ∀ g ∈ t, Poly b 3 g) :
    ∃ B, Decomp b j (times t) B ∧
      ∀ s, Terms (vars b (j+1)) 2 j h.poly.length (fun q => B q s) := by
  let z : U → Shift.Z := fun u i => factors t i u
  have hz : ∀ i, Poly b 3 (fun u => z u i) := factors_poly t ok
  have qv := fun i => (Poly.cut hz (Shift.indexBound (j+1)) i).coefficients
  have cv := fun i => (Poly.cut hz (j+1) i).coefficients
  let theta : Bits (Q b (j+1)) → Shift.Y :=
    fun q i => dot (qList b (j+1)) q (qv i).choose
  let D : Shift.Term → Bits (C b (j+1)) := fun a => (cv a.1).choose
  let sub : Subst h.formula U Unit (Q b (j+1)) (C b (j+1)) Unit
      (cList b (j+1)) (mu b (j+1)) (coeff b (j+1)) := {
    list := [()]
    weight := fun _ _ => true
    z := fun _ _ => z
    theta := fun _ _ => theta
    d := fun _ _ => D
    linear := fun _ _ q r => funext fun i => dot_add_left _ q r _
    map_shift := fun _ _ u => funext fun i => (qv i).choose_spec u
    map_coeff := fun _ _ u a => (cv a.1).choose_spec u }
  have ht := row_terms h theta (fun i => linear_poly (qv i).choose) D
  refine ⟨fun q => sub.row () q (), ⟨?_, fun s => (ht s).form⟩, ht⟩
  intro u q
  have e := sub.recover_row () u q ()
  change _ = Shift.mon h.l (z u) at e
  rw [l] at e
  exact e.trans (factors_mon t _ len u)

theorem decompose_terms (h : Identity (j+1))
    (l : h.l = List.range (Shift.width (j+1))) (hf : Terms b 3 (j+1) n f) :
    ∃ B, Decomp b j f B ∧
      ∀ s, Terms (vars b (j+1)) 2 j (n*h.poly.length) (fun q => B q s) := by
  induction hf with
  | term t len ok => rw [Nat.one_mul]; exact term_split h l t len ok
  | zero =>
    exact ⟨fun _ _ => false, ⟨fun _ _ => dot_zero _ _, fun _ => .zero⟩, fun _ => .zero⟩
  | add _ _ ih il =>
    obtain ⟨A, ⟨ha, ha'⟩, ca⟩ := ih
    obtain ⟨B, ⟨hb, hb'⟩, cb⟩ := il
    rw [Nat.add_mul]
    refine ⟨fun q => add (A q) (B q), ⟨?_, fun s => .add (ha' s) (hb' s)⟩,
      fun s => .add (ca s) (cb s)⟩
    intro u q
    have combine (r : Bits (Q b (j+1))) :
        add (add (A q) (B q)) (add (A r) (B r)) =
        add (add (A q) (A r)) (add (B q) (B r)) := by
      funext i
      exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)))
        (A q i) (B q i) (A r i) (B r i)
    rw [combine, dot_add_right, ha, hb]

def hBudget (j : Nat) :=
  (Shift.width j + 1)^(j + Shift.indexBound j * 2^j)

theorem compact_identity (j : Nat) :
    ∃ h : Identity j, h.l = List.range (Shift.width j) ∧ h.poly.length ≤ hBudget j := by
  let l := List.range (Shift.width j)
  have len : l.length = Shift.width j := List.length_range
  obtain ⟨p, nd, sub, hp, e⟩ := Shift.compact_tower j l len
  refine ⟨⟨l, len, p, hp, e⟩, rfl, ?_⟩
  have h := Shift.dictionary_length l (Shift.indexBound j) (2^j) j
  rw [len] at h
  exact Nat.le_trans (List.Nodup.length_le_of_subset nd sub) h


section Masked

variable {I J S T : Type}
variable (w : Layers U X I J S T) (js : List J)
variable (hj : ∀ i, i ∈ js) (hs : ∀ i, i ∈ w.ss) (ht : ∀ i, i ∈ w.tt)
variable (hd : ∀ x s t, Terms (js.map (fun i (q : Bits J) => q i)) 2 j n
  (fun q => w.D x q s t))

include hj hs ht hd in
theorem record_terms (p : Key J (S × T) → Bits J × Bits (S × T))
    (hp : p = Key.first ∨ p = Key.second ∨ p = Key.third) (x : X) :
    Terms (kBasis js (cross w.ss w.tt)) 3 j (w.ss.length * (w.tt.length * n))
      (fun k => (params w).answer x (p k).1 (p k).2) := by
  have aux := kBasis_proj hj (product_full hs ht) p hp
  refine Terms.total w.ss
    (fun s k => dot w.tt (fun t => (p k).2 (s,t)) (w.D x (p k).1 s)) ?_
  intro s _
  refine Terms.total w.tt (fun t k => (p k).2 (s,t) && w.D x (p k).1 s t) ?_
  intro t _
  apply Terms.mask (Poly.atom (aux.2 (s,t)))
  refine (hd x s t).pull (fun k => (p k).1) ?_
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact aux.1 i

include hj hs ht hd in
theorem child_terms (x : X) :
    Terms (kBasis js (cross w.ss w.tt)) 3 j
      ((kBasis js (cross w.ss w.tt)).length * n)
      (fun k => Gate.eval (params w) x k) := by
  have a := record_terms w js hj hs ht hd Key.first (by simp) x
  have b := record_terms w js hj hs ht hd Key.second (by simp) x
  have c := record_terms w js hj hs ht hd Key.third (by simp) x
  refine ((a.add b).add c).more ?_
  rw [kBasis_length, cross_size, Nat.mul_assoc 3, Nat.add_mul js.length, Nat.mul_assoc]
  omega

end Masked

/-- 一次三方分解。为避免依赖不同输出坐标共用同一分解的优化，
    对内积坐标逐项相加。局部额外倍数 3|S||T| 至多是子密钥的比特数。 -/
theorem counted_step {F : U → X → Bool}
    (hf : ∀ x, Terms b 3 (j+2) n (fun u => F u x)) :
    ∃ a : DPF.Step U X F, ∃ b' : List (Gate.Key a.J a.K → Bool),
      (∀ x, Terms b' 3 j
        (b'.length * (n * hBudget (j+2) * hBudget (j+1))) (fun k => a.child k x)) ∧
      (∀ u v, (∀ g ∈ b', g u = g v) → u = v) ∧
      (∃ l : List a.I, ∀ i, i ∈ l) ∧
      (∃ l : List a.J, ∀ i, i ∈ l) ∧
      (∃ l : List a.K, ∀ i, i ∈ l) ∧
      b'.length ≤ DPF.Size.step (j+2) b.length := by
  obtain ⟨h,l,hl⟩ := compact_identity (j+2)
  obtain ⟨h',l',hl'⟩ := compact_identity (j+1)
  let bv := vars b (j+2)
  have hB := fun x => decompose_terms h l (hf x)
  let B := fun x => (hB x).choose
  have hD := fun x s => decompose_terms h' l' (((hB x).choose_spec.2 s).up)
  let w : Layers U X (Q b (j+2)) (Q bv (j+1)) (C b (j+2)) (C bv (j+1)) := {
    ss := cList b (j+2)
    tt := cList bv (j+1)
    mu := mu b (j+2)
    eta := mu bv (j+1)
    left := coeff b (j+2)
    right := coeff bv (j+1)
    D x q s := (hD x s).choose q }
  have h₁ : First w (fun x u => F u x) B := fun u x q => (hB x).choose_spec.1.1 u q
  have h₂ : Second w B := fun q x a s => (hD x s).choose_spec.1.1 q a
  let a := Step.ofLayers w (fun x u => F u x) B h₁ h₂
  let js := qList bv (j+1)
  have hj : ∀ i, i ∈ js := indices_full _ _
  have hs : ∀ i, i ∈ w.ss := indices_full _ _
  have ht : ∀ i, i ∈ w.tt := indices_full _ _
  have hk := product_full hs ht
  refine ⟨a, kBasis js (cross w.ss w.tt), ?_, kBasis_covers hj hk,
    ⟨qList b (j+2), indices_full _ _⟩, ⟨js,hj⟩, ⟨_,hk⟩, ?_⟩
  · have hcost := Nat.mul_le_mul (Nat.mul_le_mul_left n hl) hl'
    exact child_terms w js hj hs ht (fun x s t => ((hD x s).choose_spec.2 t).more hcost)
  · have bound : (kBasis js (cross w.ss w.tt)).length ≤ Size.step (j+2) b.length := by
      rw [kBasis_length, cross_size]
      exact vector_size b j
    exact bound

end DPF.Coordinates
