import DPF.Shift

/-!
# A direct, larger representation using only Boolean monomials

The formal series construction proves existence and the degree bounds. It
does not use the extension field compression in Sections 10–11 of the PDF.
Here we show that one can work in a finite dictionary even if all linear
forms are expanded. The dictionary has at most 2^(O((j+1)^3 * 2^j)) entries.
To obtain a polynomial bound in the input domain, group (J+1)^3 input bits
at the root, rather than one input bit per factor. The dictionary only
uses indices in the actual list L, which can be chosen as List.range.
-/
namespace DPF.Shift

def relabel (g : Nat → Nat) (t : Term) : Term :=
  (t.1.map g,t.2.map (List.map g))

def pull (g : Nat → Nat) (y : Y) : Y := fun U => y (U.map g)

theorem mon_map (g : Nat → Nat) (A : Row) (z : Z) :
    mon (A.map g) z = mon A (z ∘ g) := by
  induction A <;> simp_all [mon]

theorem prodY_map (g : Nat → Nat) (Us : List Row) (y : Y) :
    prodY (Us.map (List.map g)) y = prodY Us (pull g y) := by
  induction Us with
  | nil => rfl
  | cons U Us ih => simp only [List.map_cons,prodY,ih]; rfl

theorem eval_map (g : Nat → Nat) (p : Expr) (z : Z) (y : Y) :
    eval (p.map (relabel g)) z y = eval p (z ∘ g) (pull g y) := by
  simp only [eval,total_map,relabel,mon_map,prodY_map]

theorem pull_shift (g : Nat → Nat) (z : Z) (y : Y) :
    pull g (shift z y) = shift (z ∘ g) (pull g y) := by
  funext U; simp [pull,shift,mon_map]

theorem delta_map (g : Nat → Nat) (p : Expr) (z : Z) (y : Y) :
    delta (eval (p.map (relabel g))) z y = delta (eval p) (z ∘ g) (pull g y) := by
  simp only [delta,eval_map,pull_shift]

theorem parity_reduce (p : Expr) :
    ∃ q : Expr, q.Nodup ∧ q ⊆ p ∧ eval q = eval p := by
  induction p with
  | nil => exact ⟨[],by simp,by simp,rfl⟩
  | cons t ts ih =>
    obtain ⟨q,hn,hs,he⟩ := ih
    by_cases hmem : t ∈ q
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem hmem
      have sub : (a ++ b).Sublist (a ++ t::b) := ((List.Sublist.refl b).cons t).append_left a
      refine ⟨a ++ b,sub.nodup hn,?_,?_⟩
      · exact fun _ h => List.mem_cons_of_mem t (hs (sub.subset h))
      · funext z y
        change eval (a ++ b) z y = ((mon t.1 z && prodY t.2 y) ^^ eval ts z y)
        rw [←he]
        simp only [eval,total_append,total]
        rw [Bool.xor_left_comm (mon _ _ && _)]
        simp
    · refine ⟨t::q,List.nodup_cons.mpr ⟨hmem,hn⟩,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (hs h))
      · funext z y
        change ((mon t.1 z && prodY t.2 y) ^^ eval q z y) =
          ((mon t.1 z && prodY t.2 y) ^^ eval ts z y)
        rw [he]

variable {α β γ : Type}

def cart (L : List α) (M : List β) (f : α → β → γ) : List γ :=
  L.flatMap fun a => M.map (f a)

theorem cart_length (L : List α) (M : List β) (f : α → β → γ) :
    (cart L M f).length = L.length * M.length := by
  induction L with
  | nil => simp [cart]
  | cons i is ih =>
    unfold cart at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem cart_mem {L : List α} {M : List β} {f : α → β → γ} {a b}
    (ha : a ∈ L) (hb : b ∈ M) : f a b ∈ cart L M f :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def fixed (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => cart L (fixed L n) List.cons

def words (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: cart L (words L n) List.cons

theorem fixed_length (L : List α) (n : Nat) : (fixed L n).length = L.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fixed,cart_length,ih,Nat.pow_succ,Nat.mul_comm]

theorem words_le (L : List α) (n : Nat) : (words L n).length ≤ (L.length+1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.length_cons,cart_length,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm _ L.length]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (by omega))

theorem mem_fixed {L l : List α} {n} (len : l.length = n) (hl : l ⊆ L) : l ∈ fixed L n := by
  subst n
  induction l with
  | nil => simp [fixed]
  | cons x xs ih =>
    rw [List.length_cons,fixed]
    exact cart_mem (hl (by simp)) (ih (fun _ h => hl (List.mem_cons_of_mem x h)))

theorem mem_words {L l : List α} {n} (len : l.length ≤ n) (hl : l ⊆ L) : l ∈ words L n := by
  induction l generalizing n with
  | nil => cases n <;> simp [words]
  | cons x xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      rw [words]
      exact List.mem_cons_of_mem [] (cart_mem (hl (by simp)) (ih (by simpa using len)
        (fun _ h => hl (List.mem_cons_of_mem x h))))

/-- All coefficient columns, indexed by the z monomial and the exact ordered
list of y variables. Ordered lists allow repetition. -/
def dictionary (L : Row) (k d r : Nat) : Expr :=
  cart (words L r) (fixed (words L k) d) Prod.mk

theorem dictionary_length (L : Row) (k d r : Nat) :
    (dictionary L k d r).length ≤ (L.length+1)^(r+k*d) := by
  rw [dictionary,cart_length,fixed_length,Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (words_le _ _) (Nat.pow_le_pow_left (words_le _ _) _)

theorem relabel_subset {p : Expr} {k d r : Nat} (hp : Valid k d r p)
    (L : Row) (g : Nat → Nat) (hg : ∀ i, g i ∈ L) :
    p.map (relabel g) ⊆ dictionary L k d r := by
  intro t ht
  obtain ⟨t,ht₁,rfl⟩ := List.mem_map.mp ht
  obtain ⟨ha,hb,hc⟩ := hp t ht₁
  have incl (A : Row) : A.map g ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hg i
  apply cart_mem (mem_words (by simpa using ha : (t.1.map g).length ≤ r) (incl _))
  apply mem_fixed (by simpa using hb)
  intro x hx
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hx
  exact mem_words (by simpa using hc U hu) (incl U)

theorem valid_dictionary (L : Row) (k d r : Nat) : Valid k d r (dictionary L k d r) := by
  have wlen {m} (l : Row) (h : l ∈ words L m) : l.length ≤ m := by
    induction m generalizing l with
    | zero => simp [words] at h; simp [h]
    | succ m ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
        simpa using ih a ha
  intro t ht
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  refine ⟨wlen a ha,?_⟩
  change b.length = d ∧ ∀ u ∈ b, u.length ≤ k
  clear hs ht
  induction d generalizing b with
  | zero => simp [fixed] at hb; simp [hb]
  | succ d ih =>
    obtain ⟨u,hu,hg⟩ := List.mem_flatMap.mp hb
    obtain ⟨s,hh,rfl⟩ := List.mem_map.mp hg
    obtain ⟨he,hs⟩ := ih s hh
    simp [he,wlen u hu]
    exact hs

theorem compact_tower (j : Nat) (L : Row) (hl : L.length = width j) :
    ∃ p : Expr, p.Nodup ∧ p ⊆ dictionary L (indexBound j) (2^j) j ∧
      Valid (indexBound j) (2^j) j p ∧
      ∀ z y, delta (eval p) z y = mon L z := by
  obtain ⟨p,hp,he⟩ := tower j L hl
  have hl' : 0 < L.length := by rw [hl]; cases j <;> simp [width]
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp hl'
  let g := fun i => if i ∈ L then i else a
  have hg (i) : g i ∈ L := by unfold g; split <;> assumption
  have fix : L.map g = L := by
    rw [List.map_congr_left (g:=id) (by intro i hi; simp [g,hi]),List.map_id]
  obtain ⟨q,hn,hq,heq⟩ := parity_reduce (p.map (relabel g))
  have sub := relabel_subset hp L g hg
  have subq : q ⊆ dictionary L (indexBound j) (2^j) j := fun _ h => sub (hq h)
  refine ⟨q,hn,subq,fun t ht => valid_dictionary L _ _ _ t (subq ht),fun z y => ?_⟩
  rw [heq,delta_map,delta,he,←mon_map,fix]

end DPF.Shift
