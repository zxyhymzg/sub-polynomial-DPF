import DPF.ShiftCompact

/-!
# Interpolation on small Boolean supports

For each fixed z, the difference of a valid polynomial has degree at most d
in y. Thus the full system in the unknown coefficient bits only needs rows
indexed by y of support at most d. This implication is proved for *any*
candidate polynomial, independently of the tower construction.
-/
namespace DPF.Shift

def put (u : Row) (b : Bool) (y : Y) : Y := fun i => if i = u then b else y i

def diff (u : Row) (f : C) : C := fun y => f (put u true y) ^^ f (put u false y)

def Deg : Nat → C → Prop
  | 0, f => ∀ y y', f y = f y'
  | d+1, f => ∀ u, Deg d (diff u f)

variable {d : Nat} {f g : C}

theorem Deg.constant (d : Nat) (a : Bool) : Deg d (fun _ => a) := by
  induction d generalizing a with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ih _

theorem Deg.add (h : Deg d f) (hg : Deg d g) : Deg d (fun y => f y ^^ g y) := by
  induction d generalizing f g with
  | zero => intro y z; dsimp; rw [h y z, hg y z]
  | succ d ih =>
    intro u
    have e : diff u (fun y => f y ^^ g y) = fun y => diff u f y ^^ diff u g y := by
      funext y
      simp only [diff,Bool.xor_assoc]
      rw [Bool.xor_left_comm (g _)]
    rw [e]
    exact ih (h u) (hg u)

theorem Deg.scale (h : Deg d f) (a : Bool) : Deg d (fun y => a && f y) := by
  cases a
  · exact Deg.constant _ _
  · simpa

theorem Deg.restrictAt (h : Deg d f) (u : Row) (b : Bool) :
    Deg d (fun y => f (DPF.Shift.put u b y)) := by
  induction d generalizing f with
  | zero => exact fun _ _ => h _ _
  | succ d ih =>
    intro v
    by_cases he : u = v
    · subst v
      have e (a : Bool) (y : Y) : put u b (put u a y) = put u b y := by
        funext i; by_cases heq : i = u <;> simp [put,heq]
      unfold diff; simp only [e,Bool.xor_self]
      exact Deg.constant _ _
    · have e (a : Bool) (y : Y) : put u b (put v a y) = put v a (put u b y) := by
        funext i
        by_cases hi : i = u
        · subst i; simp [put,he]
        · simp [put,hi]
      unfold diff; simp only [e]
      exact ih (h v)

theorem Deg.factor (h : Deg d f) (u : Row) (a : Bool) :
    Deg (d+1) (fun y => (y u ^^ a) && f y) := by
  induction d generalizing f with
  | zero =>
    intro v y y'
    by_cases he : u = v
    · subst v
      simp only [diff,show ∀ b : Bool, ∀ y : Y, put u b y u = b from fun _ _ => by simp [put]]
      rw [h (put u true y) (put u true y'),h (put u false y) (put u false y')]
    · simp only [diff,show ∀ b : Bool, ∀ y : Y, put v b y u = y u from fun _ _ => by simp [put,he]]
      rw [h (put v true y) (put v false y),h (put v true y') (put v false y')]
      simp
  | succ d ih =>
    intro v
    by_cases he : u = v
    · subst v
      unfold diff; cases a <;> simp [put]
      · exact h.restrictAt u true
      · exact h.restrictAt u false
    · have eq : diff v (fun y => (y u ^^ a) && f y) = fun y => (y u ^^ a) && diff v f y := by
        funext y
        simp only [diff,show ∀ b : Bool, ∀ y : Y, put v b y u = y u from fun _ _ => by simp [put,he],
          Bool.and_xor_distrib_left]
      rw [eq]
      exact ih (h v)

theorem prodY_deg (us : List Row) (v : Y) :
    Deg us.length (fun y => prodY us (fun U => y U ^^ v U)) := by
  induction us with
  | nil => exact Deg.constant _ _
  | cons u us ih => exact ih.factor u (v u)

theorem eval_deg {p : Expr} {k r} (hp : Valid k d r p) (z : Z) (v : Y) :
    Deg d (fun y => eval p z (fun U => y U ^^ v U)) := by
  induction p with
  | nil => exact Deg.constant _ _
  | cons t ts ih =>
    have h := prodY_deg t.2 v
    rw [(hp t (by simp)).2.1] at h
    exact (h.scale (mon t.1 z)).add (ih (fun i hi => hp i (List.mem_cons_of_mem t hi)))

theorem delta_deg {p : Expr} {k r} (hp : Valid k d r p) (z : Z) :
    Deg d (delta (eval p) z) := by
  have h : Deg d (eval p z) := by simpa using eval_deg hp z (fun _ => false)
  exact (eval_deg hp z (fun U => mon U z)).add h

def indicator {α : Type} [DecidableEq α] (xs : List α) : α → Bool :=
  fun i => decide (i ∈ xs)

theorem put_true (u : Row) (l : List Row) :
    put u true (indicator l) = indicator (u::l) := by
  funext i
  by_cases h : i = u <;> simp [put,indicator,h]

theorem put_false (u : Row) (l : List Row) :
    put u false (indicator l) = indicator (l.filter (· != u)) := by
  funext i
  by_cases h : i = u <;> simp [put,indicator,h]

theorem small_support (dom : List Row) (h : Deg d f) (b : Bool)
    (he : ∀ l : List Row, l ⊆ dom → l.length ≤ d → f (indicator l) = b) :
    ∀ l : List Row, l ⊆ dom → f (indicator l) = b := by
  induction d generalizing f b with
  | zero => intro l _; rw [h (indicator l) (indicator [])]; exact he [] (by simp) (by simp)
  | succ d ih =>
    intro l
    induction l with
    | nil => exact fun hl => he _ hl (by simp)
    | cons u us ih' =>
      intro hl
      have hu : u ∈ dom := hl (by simp)
      have hs : us ⊆ dom := fun _ hx => hl (List.mem_cons_of_mem u hx)
      by_cases hmem : u ∈ us
      · have e : indicator (u::us) = indicator us := by
          funext i
          by_cases heq : i = u <;> simp [indicator,heq,hmem]
        rw [e]; exact ih' hs
      · have h0 : diff u f (indicator us) = false := by
          apply ih (h u) false _ us hs
          intro v hv hlen
          have hx : u::v ⊆ dom := by
            intro i hi; rcases List.mem_cons.mp hi with rfl | hi
            · exact hu
            · exact hv hi
          have hy : v.filter (· != u) ⊆ dom :=
            fun _ hi => hv (List.mem_filter.mp hi).1
          rw [diff, put_true,put_false,he _ hx (by simpa using hlen),
            he _ hy (Nat.le_trans (List.length_filter_le _ _) (by omega)),Bool.xor_self]
        have e : put u false (indicator us) = indicator us := by
          funext i
          by_cases heq : i = u <;> simp [put,indicator,heq,hmem]
        rw [diff,put_true,e,ih' hs] at h0
        cases b <;> simpa using h0

theorem words_iff {α : Type} {L l : List α} {n} :
    l ∈ words L n ↔ l.length ≤ n ∧ l ⊆ L := by
  refine ⟨?_,fun h => mem_words h.1 h.2⟩
  induction n generalizing l with
  | zero => simp [words]; intro h; simp [h]
  | succ n ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hl,hs⟩ := ih ha
      exact ⟨by simpa using hl, by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hi; exact hs hx⟩

theorem fixed_sub {α : Type} {L l : List α} {n} (h : l ∈ fixed L n) : l ⊆ L := by
  induction n generalizing l with
  | zero => simp [fixed] at h; simp [h]
  | succ n ih =>
    obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hi
    · exact ih ha hx

theorem mon_congr {A : Row} {z z' : Z} (h : ∀ i ∈ A, z i = z' i) :
    mon A z = mon A z' := by
  induction A with
  | nil => rfl
  | cons i is ih =>
    rw [mon,mon,h i (by simp),ih (fun x hx => h x (List.mem_cons_of_mem i hx))]

theorem prodY_congr {A : List Row} {y y' : Y} (h : ∀ i ∈ A, y i = y' i) :
    prodY A y = prodY A y' := by
  induction A with
  | nil => rfl
  | cons i is ih =>
    rw [prodY,prodY,h i (by simp),ih (fun x hx => h x (List.mem_cons_of_mem i hx))]

theorem dictionary_congr {p : Expr} {L : Row} {k r} {z z' : Z} {y y' : Y}
    (hp : p ⊆ dictionary L k d r)
    (hz : ∀ i ∈ L, z i = z' i)
    (hy : ∀ i ∈ words L k, y i = y' i) :
    eval p z y = eval p z' y' := by
  apply total_congr
  intro t ht
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp (hp ht)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  simp only
  rw [mon_congr (A:=a) (fun i hi => hz i ((words_iff.mp ha).2 hi)),
      prodY_congr (A:=b) (fun i hi => hy i (fixed_sub hb hi))]

theorem restrict_indicator {α : Type} [DecidableEq α] (L : List α) (f : α → Bool) :
    ∀ i ∈ L, indicator (L.filter f) i = f i := by
  intro i hi
  simp [indicator,hi]

/-- A row consists of a z assignment and a sparse y assignment, encoded by
their support lists. Repeated rows do not affect consistency. -/
def testRows (L : Row) (k d : Nat) :=
  cart (words L L.length) (words (words L k) d) Prod.mk

def row (p : Expr) (u : Row × List Row) :=
  delta (eval p) (indicator u.1) (indicator u.2)

/-- The map on selected coefficient columns is GF(2)-linear. -/
theorem row_add (p q : Expr) (u : Row × List Row) :
    row (p ++ q) u = (row p u ^^ row q u) := by
  simp only [row,delta,eval,total_append,Bool.xor_assoc]
  rw [Bool.xor_left_comm (total q _)]

theorem tests_complete {p : Expr} {L : Row} {k r} (hp : p ⊆ dictionary L k d r) :
    (∀ u ∈ testRows L k d, row p u = mon L (indicator u.1)) ↔
      ∀ z y, delta (eval p) z y = mon L z := by
  refine ⟨?_,fun h u _ => h _ _⟩
  intro h z y
  let s := L.filter z
  let t := (words L k).filter y
  have hs : s ∈ words L L.length := mem_words (List.length_filter_le _ _) (by
    intro i hi; exact (List.mem_filter.mp hi).1)
  have ht : t ⊆ words L k := by intro i hi; exact (List.mem_filter.mp hi).1
  have hz : ∀ i ∈ L, indicator s i = z i := restrict_indicator _ _
  have hy : ∀ i ∈ words L k, indicator t i = y i := restrict_indicator _ _
  have hm : ∀ i ∈ words L k, shift (indicator s) (indicator t) i = shift z y i := by
    intro i hi
    rw [shift,shift,hy i hi,mon_congr (A:=i) (fun j hj => hz j ((words_iff.mp hi).2 hj))]
  have hv : Valid k d r p := fun t ht => valid_dictionary L k d r t (hp ht)
  have he : delta (eval p) (indicator s) (indicator t) = mon L (indicator s) := by
    apply small_support _ (delta_deg hv (indicator s)) _ _ t ht
    intro l hl hn
    exact h (s,l) (cart_mem hs (mem_words hn hl))
  rw [delta,dictionary_congr hp hz hm,dictionary_congr hp hz hy,mon_congr hz] at he
  exact he

end DPF.Shift
