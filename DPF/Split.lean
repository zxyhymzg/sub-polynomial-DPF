import DPF.Forms
import DPF.VectorSize
import DPF.Shift

/-!
从一个任务得到全部查询和答案的存在性及形式。坐标采用有序单项式的
宽松上界，选择系数矩阵只依赖公开任务。此模块不估算任务的展开时间。
-/
namespace DPF.Coordinates
open DPF.Gate
variable {U : Type} {b : List (U → Bool)} {j : Nat}

/-- 存在按 0,1,...,w_j-1 排列的平移多项式。 -/
theorem standard_identity (j : Nat) :
    ∃ h : Identity j, h.l = List.range (Shift.width j) := by
  let l := List.range (Shift.width j)
  have len : l.length = Shift.width j := List.length_range
  obtain ⟨p, hp, e⟩ := Shift.tower j l len
  exact ⟨⟨l, len, p, hp, e⟩, rfl⟩

abbrev qList (b : List (U → Bool)) (j : Nat) := indices b (3 * Shift.indexBound j)
abbrev cList (b : List (U → Bool)) (j : Nat) := indices b (3 * j)
abbrev mu (b : List (U → Bool)) (j : Nat) := lift b (3 * Shift.indexBound j)
abbrev coeff (b : List (U → Bool)) (j : Nat) := lift b (3 * j)

theorem linear_poly (v : Bits (Q b j)) :
    Poly (vars b j) 1 (fun q => dot (qList b j) q v) := by
  refine Poly.total (qList b j) (fun i (q : Bits (Q b j)) => q i && v i) ?_
  intro i hi
  have a : Poly (vars b j) 1 (fun q => q i) :=
    .atom (List.mem_map.mpr ⟨i, hi, rfl⟩)
  cases v i <;> simp only [Bool.and_false, Bool.and_true]
  · exact .zero
  · exact a

theorem prod_as_times (theta : Bits (Q b j) → Shift.Y) (l : List (List Nat)) :
    (fun q => Shift.prodY l (theta q)) =
    times (l.map (fun i q => theta q i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext q
    rw [Shift.prodY, List.map_cons, times, ← ih]

theorem row_form (h : Identity (j+1))
    (theta : Bits (Q b (j+1)) → Shift.Y)
    (lin : ∀ i, Poly (vars b (j+1)) 1 (fun q => theta q i))
    (D : Shift.Term → Bits (C b (j+1))) (s : C b (j+1)) :
    Form (vars b (j+1)) 2 j
      (fun q => transpose h.formula.tags D (h.formula.coeff (theta q)) s) := by
  refine Form.total h.poly (fun t q => D t s && Shift.prodY t.2 (theta q)) ?_
  intro t ht
  apply Form.scale
  rw [prod_as_times]
  refine Form.paired _ ?_ ?_
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact lin i
  · rw [List.length_map]
    exact (h.valid t ht).2.1

/-- B 的每个坐标都是下一层的二次因子之积的和。 -/
def Decomp (b : List (U → Bool)) (j : Nat) (f : U → Bool)
    (B : Bits (Q b (j+1)) → Bits (C b (j+1))) : Prop :=
  (∀ u q, dot (cList b (j+1)) (coeff b (j+1) u)
    (add (B q) (B (add q (mu b (j+1) u)))) = f u) ∧
  (∀ s, Form (vars b (j+1)) 2 j (fun q => B q s))

/-- 同时构造 Θ 和 d。两者均是按单项式坐标展开的矩阵。 -/
theorem decompose_term (h : Identity (j+1))
    (l : h.l = List.range (Shift.width (j+1)))
    (t : List (U → Bool)) (len : t.length ≤ Shift.width (j+1))
    (ok : ∀ g ∈ t, Poly b 3 g) :
    ∃ B, Decomp b j (times t) B := by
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
  refine ⟨fun q => sub.row () q (), ?_, ?_⟩
  · intro u q
    have e := sub.recover_row () u q ()
    change _ = Shift.mon h.l (z u) at e
    rw [l] at e
    exact e.trans (factors_mon t _ len u)
  · exact row_form h theta (fun i => linear_poly (qv i).choose) D

theorem decompose (h : Identity (j+1))
    (l : h.l = List.range (Shift.width (j+1))) {f : U → Bool} (hf : Fits b (j+1) f) :
    ∃ B, Decomp b j f B := by
  induction hf with
  | term t len ok => exact decompose_term h l t len ok
  | zero =>
    refine ⟨fun _ _ => false, fun _ _ => dot_zero _ _, fun _ => .zero⟩
  | add _ _ ih il =>
    obtain ⟨A, ha, ha'⟩ := ih
    obtain ⟨B, hb, hb'⟩ := il
    refine ⟨fun q => add (A q) (B q), ?_, fun s => .add (ha' s) (hb' s)⟩
    intro u q
    have combine (r : Bits (Q b (j+1))) :
        add (add (A q) (B q)) (add (A r) (B r)) =
        add (add (A q) (A r)) (add (B q) (B r)) := by
      funext i
      exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)))
        (A q i) (B q i) (A r i) (B r i)
    rw [combine, dot_add_right, ha, hb]

end DPF.Coordinates
