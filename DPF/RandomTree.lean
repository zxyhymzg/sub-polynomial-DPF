import DPF.Majority
import DPF.Sampler
import DPF.ShiftCompact

/-!
# A logarithmic depth layout by counting all label assignments

The construction enumerates a finite multiset of labelled ternary trees.
For each fixed B the exact fraction of bad trees is an iterate of F.
A union bound on all Boolean labellings gives one tree that works for
every admissible B. The argument works with both even and odd list sizes.
-/
namespace DPF
namespace Enumeration

open Sampler

variable {P A C : Type}

def layouts (ps : List P) : Nat → List (Layout P)
  | 0 => ps.map Layout.leaf
  | h+1 =>
    let L := layouts ps h
    L.flatMap fun a => L.flatMap fun b => L.map fun c => Anchor.joined a b c

theorem depth (ps : List P) (h : Nat) :
    ∀ t ∈ layouts ps h, t.fitsDepth h := by
  induction h with
  | zero =>
    intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    trivial
  | succ h ih =>
    intro t ht
    obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp ha'
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb'
    exact Anchor.joined_depth (ih _ ha) (ih _ hb) (ih _ hc)

theorem layout_growth (ps : List P) (h : Nat) :
    (layouts ps (h+1)).length =
      (layouts ps h).length * ((layouts ps h).length * (layouts ps h).length) := by
  have length_const {X Y : Type} (L : List X) (f : X → List Y) (n : Nat)
      (e : ∀ x, (f x).length = n) : (L.flatMap f).length = L.length * n := by
    induction L with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih,e,Nat.succ_mul,Nat.add_comm]
  rw [layouts]
  exact length_const _ _ _ (fun a => length_const _ _ _ (fun _ => List.length_map _))

theorem layouts_pos {ps : List P} (hp : 0 < ps.length) (h : Nat) : 0 < (layouts ps h).length := by
  induction h with
  | zero => simpa [layouts] using hp
  | succ h ih => rw [layout_growth]; exact Nat.mul_pos ih (Nat.mul_pos ih ih)

theorem total_flat (xs : List A) (f : A → List C) (g : C → Rat) :
    Sampler.total (xs.flatMap f) g = Sampler.total xs (fun x => Sampler.total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    unfold Sampler.total at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem total_map (xs : List A) (f : A → C) (g : C → Rat) :
    Sampler.total (xs.map f) g = Sampler.total xs (fun x => g (f x)) := by
  simp [Sampler.total,Function.comp_def]

theorem total_scale (xs : List A) (f : A → Rat) (m : Rat) :
    Sampler.total xs (fun x => m*f x) = m * Sampler.total xs f := by
  induction xs with
  | nil => simp [Sampler.total]
  | cons i is ih =>
    simp only [Sampler.total,List.map_cons,List.sum_cons] at *
    grind

theorem total_flags (xs : List A) (f : A → Bool) :
    Sampler.total xs (fun x => flag (f x)) = (xs.filter f).length := by
  induction xs with
  | nil => simp [Sampler.total]
  | cons i is ih =>
    cases hi : f i <;>
      simp only [Sampler.total,List.map_cons,List.sum_cons,List.filter_cons,hi,flag,
        Bool.false_eq_true,↓reduceIte,List.length_cons] at * <;> grind

def majForm (a b c : Rat) : Rat := a*b+b*c+c*a-2*a*b*c

theorem maj_flag (a b c : Bool) :
    flag (major a b c) = majForm (flag a) (flag b) (flag c) := by
  cases a <;> cases b <;> cases c <;> simp [major,flag,majForm] <;> grind

theorem total_maj (xs : List A) (g : A → Rat) (a b : Rat) :
    Sampler.total xs (fun x => majForm (g x) a b) =
    xs.length * (a*b) + Sampler.total xs g * (a+b-2*a*b) := by
  induction xs with
  | nil => simp [Sampler.total]; grind
  | cons i is ih =>
    simp only [Sampler.total,List.map_cons,List.sum_cons,List.length_cons] at *
    unfold majForm at *
    grind

theorem total_mean {xs : List A} {g : A → Rat} {μ : Rat}
    (h : Sampler.total xs g = xs.length * μ) (a b : Rat) :
    Sampler.total xs (fun x => majForm (g x) a b) = xs.length * majForm μ a b := by
  rw [total_maj,h]
  unfold majForm
  grind

def badValue (B : P → Bool) (t : Layout P) : Rat := flag (t.bad B)

theorem triple_growth (ps : List P) (B : P → Bool) (d : Nat) (μ : Rat)
    (he : Sampler.total (layouts ps d) (badValue B) = (layouts ps d).length * μ) :
    Sampler.total (layouts ps (d+1)) (badValue B) = (layouts ps (d+1)).length * F μ := by
  let L := layouts ps d
  let g : Layout P → Rat := badValue B
  have c₁ (a b : Layout P) : Sampler.total (L.map fun c => Anchor.joined a b c) g =
      L.length * majForm (g b) (g a) μ := by
    have eq : (fun c => g (Anchor.joined a b c)) = fun c => majForm (g c) (g b) (g a) := by
      funext c
      change flag (major (a.bad B) (b.bad B) (c.bad B)) =
        majForm (flag (c.bad B)) (flag (b.bad B)) (flag (a.bad B))
      rw [maj_flag]
      unfold majForm
      grind
    rw [total_map,eq]
    have h := total_mean he (g b) (g a)
    change _ = L.length * majForm μ (g b) (g a) at h
    rw [←show majForm μ (g b) (g a) = majForm (g b) (g a) μ by unfold majForm; grind]
    exact h
  have c₂ (a : Layout P) : Sampler.total (L.flatMap fun b => L.map fun c => Anchor.joined a b c) g =
      L.length * (L.length * majForm (g a) μ μ) := by
    rw [total_flat]
    simp only [c₁]
    rw [total_scale]
    have h : Sampler.total L g = L.length * μ := he
    rw [total_mean h]
    unfold majForm
    grind
  rw [layout_growth,layouts]
  change Sampler.total (L.flatMap fun a => L.flatMap fun b => L.map fun c => Anchor.joined a b c) g =
    ((L.length * (L.length * L.length) : Nat) : Rat) * F μ
  rw [total_flat]
  simp only [c₂]
  rw [total_scale,total_scale,total_mean (show Sampler.total L g = L.length * μ from he)]
  unfold majForm F
  rw [Rat.natCast_mul, Rat.natCast_mul]
  grind

theorem exact_mean {ps : List P} (B : P → Bool) (d : Nat) {x : Rat}
    (h : ((ps.filter B).length : Rat) = ps.length * x) :
    Sampler.total (layouts ps d) (badValue B) = (layouts ps d).length * ideal x d := by
  induction d with
  | zero => rw [layouts,total_map,List.length_map,ideal,←h]; exact total_flags ps B
  | succ d ih => exact triple_growth ps B d (ideal x d) ih


theorem good_frequency {p b h : Nat} (hlen : p ≤ 2^h) (hb : 2*b < p) :
    ∃ x : Rat, (b : Rat) = p*x ∧ 3*ideal x (4*h+1) * (2:Rat)^p ≤ 1 := by
  let x : Rat := (b:Rat)/p
  have hp := Rat.natCast_pos.mpr (show 0 < p by omega)
  have hx : x * p = b := Rat.div_mul_cancel (by grind)
  have hl := Rat.natCast_le_natCast.mpr hlen
  rw [Rat.natCast_pow] at hl
  have hi := Rat.natCast_le_natCast.mpr (show 2*b+1 ≤ p by omega)
  rw [Rat.natCast_add,Rat.natCast_mul] at hi
  have hb' := Rat.natCast_nonneg (a:=b)
  have hx₀ : 0 ≤ x := by apply Rat.le_of_mul_le_mul_left _ hp; grind
  have hx₁ : 2*x ≤ 1 := by apply Rat.le_of_mul_le_mul_left _ hp; grind
  have gap : 1 ≤ 2^h*(1-2*x) := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-2*x by grind)
    grind
  have q := reach_quarter hx₀ hx₁ gap
  have hn := (ideal_half hx₀ hx₁ (3*h)).1
  have ht : 6*ideal x (3*h+1) ≤ 1 := by
    let y := ideal x (3*h)
    have h₁ := Rat.mul_nonneg (show 0 ≤ y from hn) (show 0 ≤ 20-16*y by unfold y; grind)
    have h₂ := Rat.mul_nonneg (show 0 ≤ 1-4*y by unfold y; grind) (show 0 ≤ 5+20*y-16*y*y by grind)
    change 6*F y ≤ 1
    unfold F
    grind
  have hf := rapid hx₀ (by grind) ht h
  rw [show 3*h+1+h = 4*h+1 by omega] at hf
  have hle : (2:Rat)^p ≤ (2:Rat)^(2^h:Nat) := by
    have ha := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (n:=2) (by decide) hlen)
    rw [Rat.natCast_pow,Rat.natCast_pow] at ha
    exact ha
  refine ⟨x,by grind,?_⟩
  have hf' := (ideal_half hx₀ hx₁ (4*h+1)).1
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle (by grind)) hf

theorem bad_count (ps : List P) (h : Nat) (hlen : ps.length ≤ 2^h)
    (B : P → Bool) (hB : 2*(ps.filter B).length < ps.length) :
    let L := layouts ps (4*h+1)
    3*(L.filter (fun t => t.bad B)).length * 2^ps.length ≤ L.length := by
  obtain ⟨x,hx,hq⟩ := good_frequency hlen hB
  have he := exact_mean B (4*h+1) hx
  let L := layouts ps (4*h+1)
  have e : ((L.filter (fun t => t.bad B)).length : Rat) = L.length * ideal x (4*h+1) :=
    (total_flags L (fun t => t.bad B)).symm.trans he
  have hp := Rat.mul_le_mul_of_nonneg_left hq (Rat.natCast_nonneg (a:=L.length))
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow,e]
  grind

/-- Double counting with multiplicity. If every layout fails at least one
test, the sum of failure counts must be at least the list length. -/
theorem count_union (B : List (P → Bool)) (L : List (Layout P))
    (h : ∀ l ∈ L, ∃ b ∈ B, l.bad b = true) :
    L.length ≤ (B.map (fun b => (L.filter fun l => l.bad b).length)).sum := by
  induction L with
  | nil => simp
  | cons l ls ih =>
    have aux (C : List (P → Bool)) :
        (C.map (fun b => (ls.filter fun t => t.bad b).length)).sum +
        (C.filter l.bad).length =
        (C.map (fun b => ((l::ls).filter fun t => t.bad b).length)).sum := by
      induction C with
      | nil => rfl
      | cons x xs ih' =>
        cases hx : l.bad x <;> simp only [List.map_cons,List.sum_cons,List.filter_cons,
          hx,Bool.false_eq_true,↓reduceIte,List.length_cons] at ih' ⊢ <;> omega
    have h₁ := ih (fun t ht => h t (List.mem_cons_of_mem l ht))
    obtain ⟨b,hb,he⟩ := h l (by simp)
    have h₂ : 0 < (B.filter l.bad).length :=
      List.length_pos_iff_exists_mem.mpr ⟨b,List.mem_filter.mpr ⟨hb,he⟩⟩
    rw [←aux,List.length_cons]
    omega

theorem count_multiple (B : List (P → Bool)) (L : List (Layout P)) (m : Nat)
    (h : ∀ b ∈ B, 3*(L.filter (fun t => t.bad b)).length * m ≤ L.length) :
    3*(B.map (fun b => (L.filter fun t => t.bad b).length)).sum * m ≤ L.length * B.length := by
  induction B with
  | nil => simp
  | cons b bs ih =>
    have h₁ := h b (by simp)
    have h₂ := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_succ]
    omega

def labellings [DecidableEq P] : List P → List (P → Bool)
  | [] => [fun _ => false]
  | p::ps => Shift.cart [true,false] (labellings ps) (fun a b i => if i = p then a else b i)

theorem labellings_count [DecidableEq P] (ps : List P) :
    (labellings ps).length = 2^ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [labellings, Shift.cart_length, ih, List.length_cons (a:=p), Nat.pow_succ, Nat.mul_comm]
    rfl

theorem labellings_all [DecidableEq P] (ps : List P) (B : P → Bool) :
    ∃ b ∈ labellings ps, ∀ i ∈ ps, b i = B i := by
  induction ps with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons p ps ih =>
    obtain ⟨b,hb,he⟩ := ih
    rw [labellings]
    have hp : B p ∈ [true,false] := by cases B p <;> simp
    refine ⟨_, Shift.cart_mem hp hb,?_⟩
    intro i hi
    by_cases e : i = p
    · simp [e]
    · simp [e,he i ((List.mem_cons.mp hi).resolve_left e)]

end Enumeration

open Enumeration in
/-- A single depth-(4h+1) layout protects every allowed coalition. -/
theorem short_tree {P : Type} [DecidableEq P] (ps : List P) (h t : Nat)
    (len : ps.length ≤ 2^h) (ht : 2*t < ps.length) (full : ∀ p, p ∈ ps) :
    ∃ tree : Layout P, tree.fitsDepth (4*h+1) ∧
      ∀ B : P → Bool, (ps.filter B).length ≤ t → tree.bad B = false := by
  let L := layouts ps (4*h+1)
  let C := (labellings ps).filter (fun b => decide ((ps.filter b).length ≤ t))
  have hC : C.length ≤ 2^ps.length := by
    rw [←labellings_count ps]
    exact List.length_filter_le _ _
  have valid : ∀ b ∈ C, 3*(L.filter fun l => l.bad b).length * 2^ps.length ≤ L.length := by
    intro b hb
    have he := of_decide_eq_true (List.mem_filter.mp hb).2
    exact bad_count ps h len b (by omega)
  have pos : 0 < L.length := layouts_pos (by omega) _
  apply Classical.byContradiction
  intro hn
  have hall : ∀ l ∈ L, ∃ b ∈ C, l.bad b = true := by
    intro l hl
    apply Classical.byContradiction
    intro no
    apply hn
    refine ⟨l,depth ps _ l hl,?_⟩
    intro B hb
    obtain ⟨b,hm,he⟩ := labellings_all ps B
    have e : b = B := funext fun i => he i (full i)
    subst b
    have hmem : B ∈ C := List.mem_filter.mpr ⟨hm,decide_eq_true hb⟩
    cases ee : l.bad B with
    | false => rfl
    | true => exact False.elim (no ⟨B,hmem,ee⟩)
  have hc := count_union C L hall
  have hm := count_multiple C L (2^ps.length) valid
  have hh : 3*L.length*(2^ps.length) ≤ L.length * 2^ps.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
      (Nat.le_trans hm (Nat.mul_le_mul_left _ hC))
  have hle := Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by decide))
  omega

end DPF
