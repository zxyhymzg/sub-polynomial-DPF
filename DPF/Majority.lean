import DPF.Threshold

/-!
# Removing the two designated anchors

A two-anchor formula only needs to compute its target when the two input
labels disagree. We build formulas on progressively larger anchor lists.
A wrong answer on a list forces the whole list to be monochromatic.

For n ≥ 3 split into three nonempty parts and keep all three pairs of
parts. If two children give a wrong answer, their monochromatic lists have
nonempty intersection and their union covers the original list. This costs
at most 2h extra majority levels for any n ≤ 2^h.
-/
namespace DPF
namespace Anchor
variable {P : Type}

def Flat (l : List P) (B : P → Bool) (v : Bool) : Prop := ∀ p ∈ l, B p = v

theorem flat_append (a b : List P) (B : P → Bool) (v : Bool) :
    Flat (a ++ b) B v ↔ Flat a B v ∧ Flat b B v := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.mpr (.inl hp)),
           fun p hp => h p (List.mem_append.mpr (.inr hp))⟩
  · intro h p hp
    exact (List.mem_append.mp hp).elim (h.1 p) (h.2 p)

theorem glue {a b c : List P} {B : P → Bool}
    (hb : 0 < b.length)
    (h₁ : ∃ v, Flat (a ++ b) B v)
    (h₂ : ∃ v, Flat (b ++ c) B v) :
    ∃ v, Flat a B v ∧ Flat b B v ∧ Flat c B v := by
  obtain ⟨i,hi⟩ := List.length_pos_iff_exists_mem.mp hb
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨ha,hb'⟩ := (flat_append _ _ _ _).mp hu
  obtain ⟨hb'',hc⟩ := (flat_append _ _ _ _).mp hv
  have e := (hb' i hi).symm.trans (hb'' i hi)
  subst v
  exact ⟨u,ha,hb',hc⟩

def joined (a b c : Layout P) : Layout P :=
  .node (fun i => if i.val = 0 then a else if i.val = 1 then b else c)

theorem joined_depth {a b c : Layout P} {n}
    (ha : a.fitsDepth n) (hb : b.fitsDepth n) (hc : c.fitsDepth n) :
    (joined a b c).fitsDepth (n+1) := by
  intro i
  dsimp
  split
  · exact ha
  · split
    · exact hb
    · exact hc

theorem wrong_pair : ∀ a b c v : Bool, major a b c ≠ v →
    (a ≠ v ∧ b ≠ v) ∨ (b ≠ v ∧ c ≠ v) ∨ (c ≠ v ∧ a ≠ v) := by decide

def Guard (q : (P → Bool) → Bool) (l : List P) (t : Layout P) : Prop :=
  ∀ B, t.bad B ≠ q B → ∃ v, Flat l B v

theorem joined_guard {a b c : List P} {x y z : Layout P} {q : (P → Bool) → Bool}
    (ha : 0 < a.length) (hb : 0 < b.length) (hc : 0 < c.length)
    (hx : Guard q (a++b) x) (hy : Guard q (b++c) y) (hz : Guard q (c++a) z) :
    Guard q (a++b++c) (joined x y z) := by
  intro B h
  have hw := wrong_pair (x.bad B) (y.bad B) (z.bad B) (q B) h
  simp only [flat_append]
  rcases hw with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · obtain ⟨i,fa,fb,fc⟩ := glue hb (hx B u) (hy B v)
    exact ⟨i,⟨fa,fb⟩,fc⟩
  · obtain ⟨i,fb,fc,fa⟩ := glue hc (hy B u) (hz B v)
    exact ⟨i,⟨fa,fb⟩,fc⟩
  · obtain ⟨i,fc,fa,fb⟩ := glue ha (hz B u) (hx B v)
    exact ⟨i,⟨fa,fb⟩,fc⟩

theorem chunks (l : List P) (hl : 3 ≤ l.length) :
    ∃ a b c : List P, l = a ++ b ++ c ∧
      (1 ≤ a.length ∧ l.length/3 ≤ a.length) ∧
      (1 ≤ b.length ∧ l.length/3 ≤ b.length) ∧
      (1 ≤ c.length ∧ l.length/3 ≤ c.length) := by
  let k := l.length / 3
  refine ⟨l.take k,(l.drop k).take k,(l.drop k).drop k,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · simp only [List.length_take,List.length_drop,k]
    omega

/-- Each subproblem with m anchors satisfies 3(m−2) ≤ 2(n−2).
The offset by 2 handles integer rounding exactly at n = 3, 4, 5. -/
theorem shrink {m n d : Nat} (h : 2^(d+1) * (n-2) < 3^(d+1))
    (hlen : m + n/3 ≤ n) :
    2^d * (m-2) < 3^d := by
  have h₁ : 3*(m-2) ≤ 2*(n-2) := by omega
  have h₂ := Nat.mul_le_mul_left (2^d) h₁
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at h₂
  rw [Nat.pow_succ,Nat.pow_succ] at h
  have h₃ : 2^d*(m-2)*3 < 3^d*3 := by
    rw [Nat.mul_right_comm]; exact Nat.lt_of_le_of_lt h₂ h
  exact Nat.lt_of_mul_lt_mul_right h₃

theorem expand (q : (P → Bool) → Bool) (H : Nat) (p : P)
    (pair : ∀ a b : P, ∃ t : Layout P, t.fitsDepth H ∧
       ∀ B, B a ≠ B b → t.bad B = q B)
    (d : Nat) (l : List P) (hl : 2^d * (l.length-2) < 3^d) :
    ∃ t : Layout P, t.fitsDepth (H+d) ∧ Guard q l t := by
  induction d generalizing l
  all_goals
    by_cases hs : l.length ≤ 2
    · cases l with
      | nil => exact ⟨.leaf p,trivial,fun B _ => ⟨false,by simp [Flat]⟩⟩
      | cons i is =>
        cases is with
        | nil => exact ⟨.leaf i,trivial,fun B _ => ⟨B i,by simp [Flat]⟩⟩
        | cons j js =>
          obtain rfl : js = [] := by simpa using hs
          obtain ⟨t,ht,he⟩ := pair i j
          refine ⟨t,Threshold.depth_mono _ ht (by omega),?_⟩
          intro B h
          have hij : B i = B j := Classical.byContradiction fun hn => h (he B hn)
          exact ⟨B j,by simp [Flat,hij]⟩
  · simp at hl
    omega
  · rename_i d ih
    obtain ⟨a,b,c,rfl,⟨ha,ha'⟩,⟨hb,hb'⟩,hc,hc'⟩ := chunks l (by omega)
    obtain ⟨x,hx,hx'⟩ := ih (a++b) (shrink hl (by simp only [List.length_append] at *; omega))
    obtain ⟨y,hy,hy'⟩ := ih (b++c) (shrink hl (by simp only [List.length_append] at *; omega))
    obtain ⟨z,hz,hz'⟩ := ih (c++a) (shrink hl (by simp only [List.length_append] at *; omega))
    exact ⟨_,joined_depth hx hy hz,joined_guard ha hb hc hx' hy' hz'⟩

theorem depth_sufficient {n h : Nat} (hl : n ≤ 2^h) : 2^(2*h) * (n-2) < 3^(2*h) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  have ht : n-2 < 2^h := by have : 0 < 2^h := Nat.pow_pos (by decide); omega
  calc
    _ < (2^2)^h * 2^h := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (by decide))
    _ ≤ (3^2)^h := by
      have he : ∀ i : Nat, (2^2)^i * 2^i = 8^i := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => rw [Nat.pow_succ (2^2) i,Nat.pow_succ 2 i,Nat.pow_succ 8 i,←ih,show (8:Nat) = 2^2*2 from rfl]; ac_rfl
      rw [he]
      exact Nat.pow_le_pow_left (by decide) _

theorem constant (t : Layout P) (B : P → Bool) (v : Bool) (hb : ∀ p, B p = v) :
    t.bad B = v := by
  induction t with
  | leaf p => exact hb p
  | node c ih => rw [Layout.bad,ih,ih,ih]; cases v <;> rfl

theorem flat_answer (l : List P) (b : P → Bool) (v : Bool) (h : ∀ p, b p = v)
    (hl : 0 < l.length) : (v = true ↔ l.length < 2*(l.filter b).length) := by
  have he : b = fun _ => v := funext h
  rw [he]
  have ht : l.filter (fun _ => true) = l := by clear hl; induction l <;> simp_all
  have hf : l.filter (fun _ => false) = [] := by clear hl; induction l <;> simp_all
  cases v <;> simp [ht,hf] <;> omega

end Anchor

theorem majority_tree {P : Type} (ps : List P) (h : Nat) (len : ps.length ≤ 2^h)
    (odd : ps.length % 2 = 1) (full : ∀ p, p ∈ ps) :
    ∃ t : Layout P, t.fitsDepth ((h+3)^2 + 2*h) ∧
      ∀ B : P → Bool, (t.bad B = true ↔ ps.length < 2*(ps.filter B).length) := by
  let q (B : P → Bool) := decide (ps.length < 2*(ps.filter B).length)
  have pair (a b : P) : ∃ t : Layout P, t.fitsDepth ((h+3)^2) ∧
      ∀ B, B a ≠ B b → t.bad B = q B := by
    obtain ⟨t,ht,he⟩ := anchored_threshold ps h len odd a b
    refine ⟨t,ht,fun B hd => ?_⟩
    have e := he B hd
    unfold q
    cases hb : t.bad B <;> simp [hb] at e ⊢ <;> omega
  have pos : 0 < ps.length := by omega
  obtain ⟨a,_⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨t,ht,he⟩ := Anchor.expand q _ a pair (2*h) ps (Anchor.depth_sufficient len)
  refine ⟨t,ht,fun B => ?_⟩
  by_cases eq : t.bad B = q B
  · rw [eq]; simp [q]
  · obtain ⟨v,hv⟩ := he B eq
    have hv' : ∀ p, B p = v := fun p => hv p (full p)
    rw [Anchor.constant t B v hv']
    exact Anchor.flat_answer ps B v hv' pos

end DPF
