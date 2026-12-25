import DPF.Bias
import DPF.Compiler

/-!
Concrete tree lists: cyclic initial placement, all shifted triples, and
cyclic extension to the outer code. Both bounds hold simultaneously for
the same list; building it does not inspect the coalition.
-/
namespace DPF.Placement

open Walsh Walsh.Cube
open Size (ceilRatio listLen occurrences capacity)
variable {P I α β : Type} {v h i n p m : Nat}

private theorem map_cost (l : List α) (f : α → β) (g : β → Nat) :
    budget (l.map f) g = budget l (fun z => g (f z)) := by
  simp [budget,Function.comp_def]

private theorem add_cost (l : List α) (f g : α → Nat) :
    budget l (fun z => f z + g z) = budget l f + budget l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [budget,List.map_cons,List.sum_cons] at *
    omega

private theorem flat_cost (l : List α) (f : α → List β) (g : β → Nat) (r : Nat)
    (hf : ∀ z, budget (f z) g = r) : budget (l.flatMap f) g = l.length*r := by
  induction l with
  | nil => simp [budget]
  | cons z l ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    have h := hf z
    simp only [budget,List.map_append,List.sum_append] at *
    rw [h,ih]

private theorem flat_len (l : List α) (f : α → List β) (r : Nat)
    (hf : ∀ z, (f z).length = r) : (l.flatMap f).length = l.length*r := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.flatMap_cons,List.length_append,hf,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def repeated (l : List α) (n : Nat) :=
  ((List.replicate (ceilRatio n l.length) l).flatten).take n

private theorem repeat_cost (l : List α) (n : Nat) (g : α → Nat) :
    budget (repeated l n) g ≤ ceilRatio n l.length * budget l g := by
  have h (k : Nat) : budget (List.replicate k l).flatten g = k * budget l g := by
    induction k with
    | zero => simp [budget]
    | succ k ih =>
      simp only [List.replicate_succ,List.flatten_cons,budget,List.map_append,
        List.sum_append,Nat.succ_mul] at *
      omega
  let xs := (List.replicate (ceilRatio n l.length) l).flatten
  have he : budget (xs.take n) g + budget (xs.drop n) g = budget xs g := by
    simp only [budget,← List.sum_append,← List.map_append,List.take_append_drop]
  exact Nat.le_trans (Nat.le.intro he) (Nat.le_of_eq (h _))

private theorem repeat_len (l : List α) (n : Nat) (hl : 0 < l.length) :
    (repeated l n).length = n := by
  have h (k : Nat) : (List.replicate k l).flatten.length = k * l.length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
  rw [repeated,List.length_take,h,Nat.min_eq_left]
  have hc := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self ((n+l.length-1)/l.length))
  rw [Nat.succ_mul] at hc
  unfold ceilRatio; omega

private theorem repeat_mem {l : List α} {a : α} (ha : a ∈ repeated l n) : a ∈ l := by
  obtain ⟨l',hl',ha'⟩ := List.mem_flatten.mp (List.mem_of_mem_take ha)
  have h := (List.mem_replicate.mp hl').2
  exact h ▸ ha'

private theorem filter_cost (l : List α) (b : α → Bool) :
    (l.filter b).length = budget l (fun z => if b z then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,budget,List.map_cons,List.sum_cons] at *
    cases b a <;> simp [ih,Nat.add_comm]

private theorem count_as_rat (l : List α) (b : α → Bool) :
    ((l.filter b).length : Rat) = Sampler.total l (fun z => Sampler.flag (b z)) := by
  induction l with
  | nil => simp [Sampler.total]
  | cons a l ih =>
    simp only [List.filter_cons,Sampler.total,List.map_cons,List.sum_cons] at *
    cases b a <;> simp only [Sampler.flag, List.length_cons, Bool.false_eq_true,
      ↓reduceIte] at * <;> grind

/-- Every list with the right size admits a cube indexing. -/
theorem index_list (l : List α) (hn : l.length = 2^n) :
    ∃ f : Cube n → α, (nodes n).map f = l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at hn
    | cons a l =>
      have hl : l = [] := by simpa using hn
      subst l
      exact ⟨fun _ => a,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two] at hn
    obtain ⟨f,hf⟩ := ih (l.take (2^n)) (by rw [List.length_take]; omega)
    obtain ⟨g,hg⟩ := ih (l.drop (2^n)) (by rw [List.length_drop]; omega)
    let a : Cube (n+1) → α
      | bit false z => f z
      | bit true z => g z
    refine ⟨a,?_⟩
    rw [nodes,List.map_append,List.map_map,List.map_map]
    change (nodes n).map f ++ (nodes n).map g = l
    rw [hf,hg,List.take_append_drop]

def triple (a b c : Layout P) :=
  Layout.node (fun i => if i = 0 then a else if i = 1 then b else c)

private theorem load_triple [DecidableEq P] (a b c : Layout P) (p : P) :
    (triple a b c).load p = a.load p + (b.load p + c.load p) := by
  simp [triple,Layout.load,budget,roles]

def grow (a : Cube n → Layout P) (us : List (Cube n)) :=
  us.flatMap fun u => us.flatMap fun w => (nodes n).map
    (fun z => triple (a z) (a (shift z u)) (a (shift z w)))

private theorem cost_shift (u : Cube n) (g : Cube n → Nat) :
    budget (nodes n) (fun z => g (shift z u)) = budget (nodes n) g := by
  have tr (l : List (Cube n)) (f : Cube n → Nat) :
      (budget l f : Rat) = Sampler.total l (fun z => (f z : Rat)) := by
    induction l with
    | nil => simp [budget,Sampler.total]
    | cons a l ih =>
      simp only [budget,Sampler.total,List.map_cons,List.sum_cons,Rat.natCast_add] at *
      rw [ih]
  have hc : (budget (nodes n) (fun z => g (shift z u)) : Rat) = budget (nodes n) g := by
    rw [tr,tr,translate u (fun z => (g z:Rat))]
  exact Nat.le_antisymm (Rat.natCast_le_natCast.mp (by rw [hc];exact Rat.le_refl))
    (Rat.natCast_le_natCast.mp (by rw [hc];exact Rat.le_refl))

theorem grow_cost [DecidableEq P] (a : Cube n → Layout P) (us : List (Cube n)) (p : P) :
    budget (grow a us) (Layout.load p) =
    us.length * (us.length * (3 * budget ((nodes n).map a) (Layout.load p))) := by
  apply flat_cost
  intro u
  apply flat_cost
  intro w
  rw [map_cost,map_cost]
  simp only [load_triple]
  rw [add_cost, add_cost, cost_shift u (fun z => (a z).load p),
    cost_shift w (fun z => (a z).load p)]
  omega

private theorem total_flat (l : List α) (f : α → List β) (g : β → Rat) :
    Sampler.total (l.flatMap f) g = Sampler.total l (fun a => Sampler.total (f a) g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Sampler.total,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *
    rw [ih]

def countBad (xs : List (Layout P)) (B : P → Bool) :=
  (xs.filter (fun t => t.bad B)).length

theorem grow_bad (a : Cube n → Layout P) (us : List (Cube n)) (B : P → Bool) :
    (countBad (grow a us) B : Rat) = badCount us (fun z => (a z).bad B) := by
  let f := fun z u w =>
    Sampler.flag (vote ((a z).bad B) ((a (shift z u)).bad B) ((a (shift z w)).bad B))
  rw [countBad,count_as_rat,grow,total_flat]
  calc
    _ = Sampler.total us (fun u => Sampler.total (nodes n) (fun z =>
          Sampler.total us (fun w => f z u w))) := by
        apply total_congr
        intro u
        rw [total_flat]
        simp only [total_mapped]
        exact total_swap us (nodes n) (fun w z => f z u w)
    _ = _ := total_swap us (nodes n) (fun u z => Sampler.total us (fun w => f z u w))

private theorem grow_len (a : Cube n → Layout P) (us : List (Cube n)) :
    (grow a us).length = us.length*(us.length*(nodes n).length) := by
  apply flat_len
  intro u
  apply flat_len
  intro w
  exact List.length_map _

private theorem grow_depth (a : Cube n → Layout P) (us : List (Cube n))
    (hh : ∀ z, (a z).fitsDepth i) :
    ∀ t ∈ grow a us, t.fitsDepth (i+1) := by
  intro t ht
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hu
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  rw [triple, Layout.fitsDepth]
  intro j
  split <;> first | exact hh _ | split <;> exact hh _

private theorem rate (n b : Nat) (hn : 0 < n) :
    ∃ x : Rat, (b:Rat) = n*x := by
  refine ⟨b/(n:Rat),?_⟩
  rw [Rat.mul_comm]
  have := Rat.natCast_pos.mpr hn
  exact (Rat.div_mul_cancel (by grind)).symm

/-- A witness history for exactly i rounds and one coalition. -/
def History (n₀ p t i : Nat) (e : Rat) (xs : List (Layout P)) (B : P → Bool) : Prop :=
  ∃ μ : Nat → Rat,
    (∃ b₀ : Nat, b₀ ≤ t * ceilRatio n₀ p ∧ (b₀:Rat) = n₀ * μ 0) ∧
    (∀ j, j < i → Nonempty (Sampler.Round (μ j) (μ (j+1)) e)) ∧
    (countBad xs B : Rat) = xs.length * μ i

private theorem next_history {p n₀ t : Nat} {e : Rat}
    {a : Cube n → Layout P} {us : List (Cube n)} (hu : 0 < us.length)
    (bias : Biased us e) {B : P → Bool}
    (prev : History n₀ p t i e ((nodes n).map a) B) :
    History n₀ p t (i+1) e (grow a us) B := by
  obtain ⟨μ,init,steps,freq⟩ := prev
  have hn : 0 < (nodes n).length := by rw [nodes_size]; exact Nat.pow_pos (by decide)
  have hg : 0 < (grow a us).length := by rw [grow_len]; exact Nat.mul_pos hu (Nat.mul_pos hu hn)
  obtain ⟨y,hy⟩ := rate _ (countBad (grow a us) B) hg
  have h₁ : Sampler.total (nodes n) (fun z => Sampler.flag ((a z).bad B)) =
      (nodes n).length * μ i := by
    rw [countBad,count_as_rat,total_mapped,List.length_map] at freq
    exact freq
  have h₂ : badCount us (fun z => (a z).bad B) =
      (us.length:Rat)*us.length*(nodes n).length*y := by
    rw [← grow_bad,hy,grow_len,Rat.natCast_mul,Rat.natCast_mul]
    grind
  refine ⟨fun j => if j ≤ i then μ j else y,?_,?_,?_⟩
  · simpa only [Nat.zero_le,↓reduceIte] using init
  · intro j hj
    by_cases lt : j < i
    · simp only [show j ≤ i by omega, show j+1 ≤ i by omega, ↓reduceIte]
      exact steps j lt
    · have eq : j = i := by omega
      subst j
      simp only [Nat.le_refl, show ¬(i+1 ≤ i) by omega, ↓reduceIte]
      exact ⟨Walsh.round hu bias (fun z => (a z).bad B) h₁ h₂⟩
  · simp only [show ¬(i+1 ≤ i) by omega, ↓reduceIte]
    exact hy

/-- List invariant, with the same list for all coalitions. -/
structure State [DecidableEq P] (ps : List P) (L : Size.Layout v h ps.length m)
    (e : Rat) (i : Nat) (xs : List (Layout P)) : Prop where
  len : xs.length = listLen L.n₀ L.R i
  depth : ∀ t ∈ xs, t.fitsDepth i
  load : ∀ p, budget xs (Layout.load p) ≤ occurrences L.n₀ ps.length L.R i
  hist : ∀ B : P → Bool, History L.n₀ ps.length (ps.filter B).length i e xs B

private theorem single [DecidableEq P] (ps : List P) (p : P) :
    budget ps (fun q => (Layout.leaf q).load p) = ps.count p := by
  induction ps with
  | nil => simp [budget]
  | cons a ps ih =>
    rw [List.count_cons]
    simp only [budget,List.map_cons,List.sum_cons,Layout.load] at *
    by_cases he : a = p <;> simp [he,Ne.symm,ih] <;> grind

private theorem initial [DecidableEq P] {ps : List P} (distinct : ps.Nodup)
    (all : ∀ p, p ∈ ps) (L : Size.Layout v h ps.length m) (e : Rat) :
    State ps L e 0 ((repeated ps L.n₀).map Layout.leaf) := by
  have hr := repeat_len ps L.n₀ L.ppos
  constructor
  · rw [List.length_map,hr,listLen]
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    trivial
  · intro p
    rw [map_cost,occurrences]
    have ht := repeat_cost ps L.n₀ (fun q => (Layout.leaf q).load p)
    rw [single ps p, distinct.count_of_mem (all p),Nat.mul_one] at ht
    exact ht
  · intro B
    let b := countBad ((repeated ps L.n₀).map Layout.leaf) B
    obtain ⟨x,hx⟩ := rate L.n₀ b (Nat.lt_of_lt_of_le L.ppos L.enough)
    refine ⟨fun _ => x,⟨b,?_,hx⟩,fun i hi => False.elim (by omega),?_⟩
    · unfold b countBad
      rw [filter_cost,map_cost,filter_cost,Nat.mul_comm]
      exact repeat_cost ps L.n₀ (fun p => if B p then 1 else 0)
    · rw [List.length_map,hr]; exact hx

/-- The only supplied per-round mathematical object is a finite field with
the indicated cardinality and a nonzero additive functional. No shifted
lists, bounds on actual loads, or bad-count certificates are supplied. -/
structure Inputs (L : Size.Layout v h p m) (e : Rat) : Prop where
  first : ∃ k, L.n₀ = 2^k
  power : ∀ i, i < h → ∃ q, L.R i = 2^q
  field : ∀ i, i < h → ∃ (K : Type) (f : Lean.Grind.Field K)
    (A : @Bias.FieldData K f), A.all.length = L.R i
  enough : ∀ i, i < h → ∀ n : Nat, listLen L.n₀ L.R i = 2^n →
    ((n-1:Nat):Rat) ≤ e*(L.R i:Rat)
  positive : 0 < e
  small : e*(256*(L.D:Rat)*2^h) ≤ 1

theorem Inputs.card {L : Size.Layout v h p m} {e : Rat} (s : Inputs L e) :
    ∀ i, i ≤ h → ∃ n, listLen L.n₀ L.R i = 2^n := by
  intro i
  induction i with
  | zero => intro _; exact s.first
  | succ i ih =>
    intro hi
    obtain ⟨q,hq⟩ := s.power i hi
    obtain ⟨n,hn⟩ := ih (by omega)
    exact ⟨n+q*4,by rw [listLen,hn,hq,Nat.pow_add,Nat.pow_mul]⟩

private theorem next [DecidableEq P] {ps : List P}
    {L : Size.Layout v h ps.length m} {e : Rat}
    (s : Inputs L e) (hi : i < h) {l : List (Layout P)} (prev : State ps L e i l) :
    ∃ l', State ps L e (i+1) l' := by
  classical
  obtain ⟨n,hn⟩ := s.card i (Nat.le_of_lt hi)
  obtain ⟨a,ha⟩ := index_list l (prev.len.trans hn)
  obtain ⟨K,f,A,hA⟩ := s.field i hi
  letI : Lean.Grind.Field K := f
  let us := A.shifts n
  have hu : us.length = L.R i * L.R i := by unfold us; rw [A.shifts_length,hA]
  have hb : Biased us e := A.bias (by rw [hA]; exact s.enough i hi n hn)
  have hp := A.positive n
  subst l
  have hl := prev.len
  rw [List.length_map] at hl
  refine ⟨grow a us,?_,?_,?_,?_⟩
  · rw [grow_len,hl,hu,listLen,show L.R i^4 = L.R i*L.R i*(L.R i*L.R i) by
      rw [show (4:Nat) = 2+2 by rfl, Nat.pow_add,Nat.pow_two]]
    ac_rfl
  · apply grow_depth
    intro z
    have hmem (k : Nat) (z : Cube k) : z ∈ nodes k := by
      induction z with
      | pt => simp [nodes]
      | bit b z ih =>
        rw [nodes,List.mem_append]
        cases b
        · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact prev.depth _ (List.mem_map.mpr ⟨z,hmem n z,rfl⟩)
  · intro p
    rw [grow_cost,hu,occurrences]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (prev.load p))))
    rw [show L.R i^4 = L.R i*L.R i*(L.R i*L.R i) by
      rw [show (4:Nat) = 2+2 by rfl, Nat.pow_add,Nat.pow_two]]
    exact Nat.le_of_eq (by ac_rfl)
  · intro B
    exact next_history hp hb (prev.hist B)

theorem build [DecidableEq P] {ps : List P}
    (distinct : ps.Nodup) (all : ∀ p, p ∈ ps)
    {L : Size.Layout v h ps.length m} {e : Rat} (s : Inputs L e) :
    ∃ l, State ps L e h l := by
  have aux : ∀ i, i ≤ h → ∃ l, State ps L e i l := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨_,initial distinct all L e⟩
    | succ i ih =>
      intro hi
      obtain ⟨l,hl⟩ := ih (by omega)
      exact next s hi hl
  exact aux h (Nat.le_refl _)

private theorem assign [DecidableEq I] (defaultValue : α) (ids : List I)
    (nodup : ids.Nodup) (l : List α) (hlen : l.length = ids.length) :
    ∃ f : I → α, ids.map f = l := by
  induction ids generalizing l with
  | nil =>
    have : l=[] := by simpa using hlen
    exact ⟨fun _ => defaultValue,this.symm⟩
  | cons i ids ih =>
    cases l with
    | nil => simp at hlen
    | cons a l =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp nodup
      obtain ⟨g,hg⟩ := ih hd l (by simpa using hlen)
      let f := fun j => if j=i then a else g j
      have hh : ids.map f = ids.map g := by
        apply List.map_congr_left
        intro j hj
        have hji : j ≠ i := by intro h; subst j; exact hn hj
        simp [f,hji]
      refine ⟨f,?_⟩
      rw [List.map_cons,hh,hg]
      simp [f]

/-- This concludes precisely the three placement conditions used by
General.Setup. In particular the layout is chosen before B. -/
theorem place [DecidableEq P] {ps : List P} (distinct : ps.Nodup)
    (all : ∀ p, p ∈ ps) {ids : List I} (unique : ids.Nodup)
    {L : Size.Layout v h ps.length ids.length} {e : Rat} (s : Inputs L e) (t : Nat) :
    ∃ layout : I → Layout P,
      (∀ i, (layout i).fitsDepth h) ∧
      (∀ p, budget ids (fun i => (layout i).load p) ≤ capacity L.n₀ ps.length ids.length L.R h) ∧
      (∀ B : P → Bool, (ps.filter B).length ≤ t →
        ∃ (μ : Nat → Rat) (e : Rat) (b : Nat),
          (∃ b₀ : Nat, b₀ ≤ t * ceilRatio L.n₀ ps.length ∧ (b₀:Rat) = L.n₀ * μ 0) ∧
          (∀ i, i < h → Nonempty (Sampler.Round (μ i) (μ (i+1)) e)) ∧
          0 < e ∧ e*(256*(L.D:Rat)*2^h) ≤ 1 ∧
          (b:Rat) = listLen L.n₀ L.R h * μ h ∧
          (ids.filter (fun i => (layout i).bad B)).length ≤
            ceilRatio ids.length (listLen L.n₀ L.R h) * b) := by
  classical
  obtain ⟨l,hl⟩ := build distinct all s
  have hn : 0 < l.length := by rw [hl.len]; exact L.nonempty h (Nat.le_refl _)
  let defaultTree := Layout.leaf (ps.head (by have := L.ppos; exact List.ne_nil_of_length_pos this))
  obtain ⟨g,hg⟩ := assign defaultTree ids unique (repeated l ids.length)
    (repeat_len l ids.length hn)
  let layout := fun i => if i ∈ ids then g i else defaultTree
  have he : ids.map layout = repeated l ids.length := by
    rw [← hg]
    exact List.map_congr_left (fun i hi => by simp [layout,hi])
  refine ⟨layout,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ ids
    · have hm : layout i ∈ repeated l ids.length := he ▸ List.mem_map.mpr ⟨i,hi,rfl⟩
      exact hl.depth _ (repeat_mem hm)
    · simp [layout,hi,defaultTree,Layout.fitsDepth]
  · intro p
    rw [← map_cost ids layout (Layout.load p),he]
    have hr := repeat_cost l ids.length (Layout.load p)
    rw [hl.len,Nat.mul_comm] at hr
    exact Nat.le_trans hr (Nat.mul_le_mul_right _ (hl.load p))
  · intro B hb
    obtain ⟨μ,⟨b₀,hb₀,hx⟩,steps,hy⟩ := hl.hist B
    refine ⟨μ,e,countBad l B,⟨b₀,Nat.le_trans hb₀ (Nat.mul_le_mul_right _ hb),hx⟩,
      steps,s.positive,s.small,?_,?_⟩
    · rw [hl.len] at hy; exact hy
    · have hr := repeat_cost l ids.length (fun z => if z.bad B then 1 else 0)
      rw [hl.len,← he,map_cost] at hr
      rw [filter_cost,countBad,filter_cost]
      exact hr

end DPF.Placement
