import DPF.ShiftSeries

/-! A Boolean polynomial is a finite list of monomials. Repetitions are
allowed, for both z and y. We do not merge equal terms. -/
namespace DPF.Shift

abbrev Term := List Nat × List (List Nat)
abbrev Expr := List Term

def mon : List Nat → Z → Bool
  | [], _ => true
  | i::is, z => z i && mon is z

def prodY : List (List Nat) → Y → Bool
  | [], _ => true
  | u::us, y => y u && prodY us y

def total {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a::as, f => f a ^^ total as f

def eval (p : Expr) (z : Z) (y : Y) := total p (fun t => mon t.1 z && prodY t.2 y)

def Valid (k d r : Nat) (p : Expr) :=
  ∀ t ∈ p, t.1.length ≤ r ∧ t.2.length = d ∧ ∀ u ∈ t.2, u.length ≤ k

def shift (z : Z) (y : Y) : Y := fun U => y U ^^ mon U z

def width : Nat → Nat
  | 0 => 1
  | j+1 => 2 * width j + 1
def indexBound : Nat → Nat
  | 0 => 1
  | j+1 => indexBound j + j

abbrev Fn := Z → Y → Bool
def Bound (k d r : Nat) (F : Fn) := ∃ p, Valid k d r p ∧ ∀ z y, eval p z y = F z y
def Hom (k d : Nat) (f : C) := Bound k d 0 (fun _ => f)

theorem mon_append (a b : List Nat) (z : Z) :
    mon (a ++ b) z = (mon a z && mon b z) := by
  induction a with
  | nil => simp [mon]
  | cons i is ih => simp [mon,ih,Bool.and_assoc]

theorem prodY_append (a b : List (List Nat)) (y : Y) :
    prodY (a ++ b) y = (prodY a y && prodY b y) := by
  induction a with
  | nil => simp [prodY]
  | cons i is ih => simp [prodY,ih,Bool.and_assoc]

theorem total_append {α : Type} (a b : List α) (f : α → Bool) :
    total (a ++ b) f = (total a f ^^ total b f) := by
  induction a with
  | nil => simp [total]
  | cons i is ih => simp [total,ih]

theorem total_map {α β : Type} (a : List α) (g : α → β) (f : β → Bool) :
    total (a.map g) f = total a (fun i => f (g i)) := by
  induction a with
  | nil => rfl
  | cons i is ih => simp [total,ih]

theorem total_scale {α : Type} (a : List α) (g : α → Bool) (b : Bool) :
    total a (fun i => b && g i) = (b && total a g) := by
  induction a with
  | nil => simp [total]
  | cons i is ih => simp [total,ih,Bool.and_xor_distrib_left]

theorem total_dist {α : Type} (a : List α) (f g : α → Bool) :
    total a (fun i => f i ^^ g i) = (total a f ^^ total a g) := by
  induction a with
  | nil => rfl
  | cons i is ih =>
    simp only [total, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (g i)]

theorem total_congr {α : Type} (a : List α) {f g : α → Bool}
    (h : ∀ i ∈ a, f i = g i) : total a f = total a g := by
  induction a with
  | nil => rfl
  | cons i is ih =>
    simp only [total]
    rw [h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

def mulOne (t u : Term) : Term := (t.1 ++ u.1,t.2 ++ u.2)
def mulExpr (p q : Expr) : Expr := p.flatMap fun t => q.map (mulOne t)

theorem eval_mul (p q : Expr) (z : Z) (y : Y) :
    eval (mulExpr p q) z y = (eval p z y && eval q z y) := by
  unfold eval mulExpr
  induction p with
  | nil => simp [total]
  | cons t ps ih =>
    simp only [List.flatMap_cons, total_append, total_map, ih, total]
    have e (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [e]
    congr 1
    rw [← total_scale]
    apply total_congr
    intro u _
    simp only [mulOne,mon_append,prodY_append]
    ac_rfl

theorem Valid.mul {k d r d' r' : Nat} {p q : Expr}
    (hp : Valid k d r p) (hq : Valid k d' r' q) :
    Valid k (d+d') (r+r') (mulExpr p q) := by
  intro t ht
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hbq,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hn,hn',hm⟩ := hp a ha
  obtain ⟨ho,ho',hp'⟩ := hq b hbq
  simp only [mulOne,List.length_append,hn',ho',List.mem_append]
  exact ⟨Nat.add_le_add hn ho, trivial, fun i hi => hi.elim (hm i) (hp' i)⟩

variable {k d r k' d' r' : Nat} {F G : Fn}

theorem Bound.zero : Bound k d r (fun _ _ => false) :=
  ⟨[], fun _ h => by simp at h, fun _ _ => rfl⟩

theorem Bound.term (t : Term) (h : t.1.length ≤ r ∧ t.2.length = d ∧ ∀ u ∈ t.2, u.length ≤ k) :
    Bound k d r (fun z y => mon t.1 z && prodY t.2 y) := by
  refine ⟨[t],?_,fun z y => ?_⟩
  · simpa [Valid] using h
  · simp [eval,total]

theorem Bound.mono (h : Bound k d r F) (hk : k ≤ k') (hr : r ≤ r') : Bound k' d r' F := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,?_,he⟩
  intro t ht
  obtain ⟨a,b,c⟩ := hp t ht
  exact ⟨Nat.le_trans a hr,b,fun u hu => Nat.le_trans (c u hu) hk⟩

theorem Bound.xor (h : Bound k d r F) (hg : Bound k d r G) :
    Bound k d r (fun z y => F z y ^^ G z y) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := hg
  refine ⟨p ++ q,fun i hi => (List.mem_append.mp hi).elim (hp i) (hq i),fun z y => ?_⟩
  unfold eval at *
  rw [total_append,he,hf]

theorem Bound.and (h : Bound k d r F) (hg : Bound k d' r' G) :
    Bound k (d+d') (r+r') (fun z y => F z y && G z y) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := hg
  exact ⟨_,hp.mul hq,fun z y => by rw [eval_mul,he,hf]⟩

theorem Bound.monomial (A : List Nat) (h : A.length ≤ r) :
    Bound k 0 r (fun z _ => mon A z) := by
  simpa [prodY] using Bound.term (k := k) (d := 0) (r := r) (A,[]) (by simp [h])

theorem Bound.coord (i : Nat) : Bound k 0 1 (fun z _ => z i) := by
  simpa [mon] using Bound.monomial (k:=k) (r:=1) [i] (by simp)

theorem Bound.one : Bound k 0 r (fun _ _ => true) :=
  Bound.monomial [] (by simp)

theorem Bound.sum {α : Type} (a : List α) (f : α → Fn) (h : ∀ i ∈ a, Bound k d r (f i)) :
    Bound k d r (fun z y => total a (fun x => f x z y)) := by
  induction a with
  | nil => exact Bound.zero
  | cons i is ih => exact (h i (by simp)).xor (ih (fun x hx => h x (List.mem_cons_of_mem i hx)))

theorem Hom.coord (U : List Nat) (h : U.length ≤ k) : Hom k 1 (fun y => y U) := by
  unfold Hom
  simpa [mon,prodY] using Bound.term (k := k) (d := 1) (r := 0) ([],[U]) (by simp [h])

theorem Hom.and {f g : C} (h : Hom k d f) (hg : Hom k d' g) : Hom k (d+d') (times f g) :=
  Bound.and h hg

theorem Hom.closed : Closed (Hom k d) :=
  ⟨Bound.zero, fun h g => Bound.xor h g⟩

end DPF.Shift
