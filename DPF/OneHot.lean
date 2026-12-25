import DPF.RSMain

/-!
# Sharing one-hot digits across Reed–Solomon evaluation points

One share of each letter indicator is a binary field element. For a
fixed input, a tree multiplies one selected share per digit and applies
its public binary reconstruction functional. The product contributes
at most r^d terms to the public expression of a single tree.
-/
namespace DPF.Time
open Gate

namespace OneHot

private theorem interchange {I J : Type} (is : List I) (js : List J) (f : I → J → Bool) :
    DPF.total is (fun i => DPF.total js (f i)) =
    DPF.total js (fun j => DPF.total is (fun i => f i j)) := by
  induction is with
  | nil => simp only [total_nil,total_zero]
  | cons i is ih =>
    simp only [total_cons,ih,total_add]

private theorem sum_bits {r : Nat} (f : Bits (Fin r) → Bool)
    (hf : Linear.Additive f) (w : Bits (Fin r)) :
    f w = DPF.total (List.finRange r) (fun k => w k && f (select k)) := by
  have z : f zero = false := by
    have h := hf zero zero
    rw [show add (zero : Bits (Fin r)) zero = zero from rfl] at h
    cases h₀ : f zero <;> grind
  have step (l : List (Fin r)) :
      DPF.total l (fun k => w k && f (select k)) =
      f (fun j => DPF.total l (fun k => w k && select j k)) := by
    induction l with
    | nil => exact z.symm
    | cons i l ih =>
      rw [total_cons, ih, ← show f (fun j => w i && select j i) = (w i && f (select i)) by
        cases e : w i
        · exact z
        · have he : (fun j => select j i) = select i := by
            funext j
            simp [select,eq_comm]
          simpa only [Bool.true_and] using congrArg f he, ← hf]
      rfl
  rw [step]
  apply congrArg f
  funext j
  exact (singleton_sum _ j ((List.nodup_finRange r).count_of_mem (List.mem_finRange j)) w).symm

private theorem coordinates_sum {A : Type} (l : List A) (f : A → Bool) :
    Coordinates.total l f = DPF.total l f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Coordinates.total,total_cons,ih]

private theorem scale_total {A : Type} (l : List A) (f : A → Bool) (b : Bool) :
    (b && DPF.total l f) = DPF.total l (fun i => b && f i) := by
  cases b <;> simp [total_zero]

section Expansion

open Coordinates
variable {K : Type} [Lean.Grind.Field K] {r j : Nat}
    {U T : Type} (F : BinaryField K r)

private def mul (u v : Bits (Fin r)) := F.write (F.read u * F.read v)

private theorem mul_left (f : Bits (Fin r) → Bool)
    (hf : Linear.Additive f) (v : Bits (Fin r)) :
    Linear.Additive (fun u => f (mul F u v)) := by
  intro u w
  simp only [mul, F.read_add, Lean.Grind.Semiring.right_distrib, F.map_add, hf _ _]

private theorem mul_right (f : Bits (Fin r) → Bool)
    (hf : Linear.Additive f) (u : Bits (Fin r)) :
    Linear.Additive (fun v => f (mul F u v)) := by
  intro v w
  simp only [mul, F.read_add, Lean.Grind.Semiring.left_distrib, F.map_add, hf _ _]

private def product (l : List T) (y : T → Bits (Fin r)) :=
  l.foldr (fun t a => mul F (y t) a) (F.write 1)

/-- The accumulator stores one public bit factor for each processed digit.
    Multiplication by a basis vector is absorbed into the functional on
    the remaining product and costs no additional term factor. -/
private theorem product_acc (b : List (U → Bool)) (y : U → T → Bits (Fin r))
    (atoms : ∀ t k, (fun u => y u t k) ∈ b) (l : List T)
    (acc : List (U → Bool)) (ok : ∀ g ∈ acc, Poly b 3 g)
    (len : l.length + acc.length ≤ Shift.width j)
    (f : Bits (Fin r) → Bool) (hf : Linear.Additive f) :
    Terms b 3 j (r^l.length) (fun u => times acc u && f (product F l (y u))) := by
  induction l generalizing f acc with
  | nil =>
    change Terms b 3 j (r^0) (fun u => times acc u && f (F.write 1))
    rw [Nat.pow_zero]
    cases h : f (F.write 1) with
    | false => simp only [Bool.and_false]; exact .zero
    | true =>
      simp only [Bool.and_true]
      exact .term acc (by simpa using len) ok
  | cons t l ih =>
    let term := fun k u =>
      times ((fun v => y v t k) :: acc) u &&
      f (mul F (select k) (product F l (y u)))
    have bound (k : Fin r) : Terms b 3 j (r^l.length) (term k) := by
      apply ih ((fun v => y v t k) :: acc) _ _ _ (mul_right F f hf (select k))
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | h
        · exact (Poly.atom (atoms t k)).up (by decide)
        · exact ok g h
      · simp only [List.length_cons] at *
        omega
    have e : (fun u => times acc u && f (product F (t :: l) (y u))) =
        (fun u => Coordinates.total (List.finRange r) (fun k => term k u)) := by
      funext u
      let v := product F l (y u)
      have h := sum_bits _ (mul_left F f hf v) (y u t)
      change (times acc u && f (mul F (y u t) v)) = _
      rw [h,scale_total,coordinates_sum]
      apply congrArg (DPF.total _)
      funext k
      simp only [term,times,v,Bool.and_assoc,Bool.and_left_comm]
    rw [e,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    simpa only [List.length_finRange] using
      Terms.total (List.finRange r) term (fun k _ => bound k)

theorem product_terms (b : List (U → Bool)) (y : U → T → Bits (Fin r))
    (atoms : ∀ t k, (fun u => y u t k) ∈ b) (l : List T)
    (len : l.length ≤ Shift.width j)
    (f : Bits (Fin r) → Bool) (hf : Linear.Additive f) :
    Terms b 3 j (r^l.length) (fun u => f (product F l (y u))) := by
  simpa only [times,Bool.true_and] using
    product_acc F b y atoms l [] (by simp) len f hf

end Expansion

section Weights
variable {U W A R X L : Type} {m : Nat}

/-- Collect all binary decoder entries belonging to one tree. -/
private def projection (js : List (Fin m × W)) (i : Fin m) (v : Bits W) : Bool :=
  DPF.total js (fun j => v j.2 && select j.1 i)

private theorem projection_add (js : List (Fin m × W)) (i : Fin m) :
    Linear.Additive (projection js i) := by
  intro a b
  have dist : ∀ a b c : Bool, ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by decide
  simp only [projection,add,dist,total_add]

private theorem recover_terms (enc : Masks U R (Fin m) A) (s : Space (Fin m) W L)
    (test : X → Bits A → Bits W) (target : U → X → Bool)
    (hf : Fits enc s test target) :
    ∃ f : Fin m → Bits W → Bool, (∀ i, Linear.Additive (f i)) ∧
      ∀ u w x, DPF.total (List.finRange m) (fun i => f i (test x (enc.enc u w i))) =
        target u x := by
  obtain ⟨js, hw⟩ := s.weights
  refine ⟨projection js, projection_add js,?_⟩
  intro u w x
  obtain ⟨v, evals, out⟩ := hf u w x
  unfold projection
  rw [interchange (List.finRange m) js (fun i j => test x (enc.enc u w i) j.2 && select j.1 i)]
  refine Eq.trans ?_ ((hw v).trans out)
  apply congrArg (DPF.total js)
  funext j
  exact (singleton_sum _ j.1 ((List.nodup_finRange m).count_of_mem (List.mem_finRange _))
    (fun i => test x (enc.enc u w i) j.2)).trans (evals j.1 j.2)

end Weights

section Sharing
open AG
variable {N d a m ℓ D : Nat} {W R L : Type}
    (b : Basis (Fin m) W R L m ℓ D 0)
    (repr : Option (Fin N) → Fin d → Fin a)

private def letters (u : Fin N × Bool) (t : Fin d × Fin a) : Bits W :=
  if repr (address u) t.1 = t.2 then b.one else zero

private def opened (u : Fin N × Bool) : Bits ((Fin d × Fin a) × W) :=
  fun i => letters b repr u i.1 i.2

private def chosen (x : Fin N) (t : Fin d) (y : Bits ((Fin d × Fin a) × W)) : Bits W :=
  fun w => y ((t,repr (some x) t), w)

private def check (u : Fin N × Bool) (x : Fin N) (t : Fin d) : Bool :=
  decide (repr (address u) t = repr (some x) t)

private def factors (bd : D*ℓ < m) (hd : d ≤ D) :
    Factors (b.masks (letters b repr)) (b.productSpace bd) (Fin d) (Fin N) where
  openValue := opened b repr
  positions _ := List.finRange d
  len _ := by simpa
  factor := chosen repr
  agrees := check repr
  miss u x j _ h := by
    have e := of_decide_eq_false h
    funext w
    simp only [chosen,opened,letters,ite_eq_right e]
  hit u x h j hj := by
    have e := of_decide_eq_true (List.all_eq_true.mp h j hj)
    funext w
    simp only [chosen,opened,letters,ite_eq_left e]
    rfl
  affine u r x j _ := by
    let t := (j,repr (some x) j)
    let w := fun k => r (t,k)
    have E : (fun i => chosen repr x j
        (slot (b.masks (letters b repr)) (opened b repr) u r i)) =
        (fun i => add (letters b repr u t) (b.small w i)) := by
      funext i k
      cases i with
      | some i => rfl
      | none => simp [chosen,opened,slot,add,b.vanishes,zero,t]
    rw [E]
    exact b.param w _

private theorem equal_point (inj : ∀ u v, repr u = repr v → u = v)
    (u : Fin N × Bool) (x : Fin N) :
    (List.finRange d).all (check repr u x) = point u x := by
  rw [← address_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,check,decide_eq_true_iff]
  exact ⟨fun h => inj _ _ (funext fun j => h j (List.mem_finRange j)),
    fun h j _ => by rw [h]⟩

private theorem pair_length {I J : Type} (l : List I) (s : List J) :
    (pairs l s).length = l.length * s.length := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    change (s.map (fun j => (i,j)) ++ pairs l s).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul,Nat.add_comm]

end Sharing

end OneHot

open OneHot AG

/-- Share each one-hot coordinate independently. The root for tree i
    evaluates one product of d selected field elements, followed by its
    public binary projection. All terms use the same root secret. -/
theorem oneHot {N d a r m D j : Nat} {K : Type} [Lean.Grind.Field K]
    (F : BinaryField K r) (room : m+1 ≤ 2^r) (hm : 0 < m) (hd : d ≤ D)
    (fit : d ≤ Shift.width j) (repr : Option (Fin N) → Fin d → Fin a)
    (inj : ∀ u v, repr u = repr v → u = v) :
    ∃ (A R : Type) (as : List A) (rs : List R)
      (enc : Masks (Fin N × Bool) R (Fin m) A) (f : Fin m → Bits A → Fin N → Bool),
      (∀ i, i ∈ as) ∧ (∀ i, i ∈ rs) ∧ as.length ≤ d*a*r ∧ rs.length ≤ d*a*r*m ∧
      (∀ c, ((List.finRange m).filter c).length ≤ m/(4*D) → enc.Rank c) ∧
      (∀ u w x, DPF.total (List.finRange m) (fun i => f i (enc.enc u w i) x) = point u x) ∧
      (∀ i x, Coordinates.Terms (as.map (fun i (y : Bits A) => y i))
        3 j (r^d) (fun y => f i y x)) := by
  let ℓ := m/(4*D)
  have bd : D*ℓ < m := by
    have e := Nat.mul_div_le m (4*D)
    rw [Nat.mul_assoc] at e
    unfold ℓ
    omega
  obtain ⟨z,hz,distinct⟩ := F.points room
  let b := RS.code F z hz distinct ℓ D
  let enc := b.masks (letters b repr)
  let test := factors b repr bd hd
  have ok : Fits enc (b.space bd) test.test point :=
    test.fits point (equal_point repr inj)
  obtain ⟨f,additive,correct⟩ := recover_terms _ _ _ _ ok
  let ts := pairs (List.finRange d) (List.finRange a)
  let as := pairs ts (List.finRange r)
  let rs := pairs ts (pairs (List.finRange ℓ) (List.finRange r))
  have full : ∀ t, t ∈ ts := fun t =>
    in_pairs (List.mem_finRange t.1) (List.mem_finRange t.2)
  have allA : ∀ i, i ∈ as := fun i => in_pairs (full i.1) (List.mem_finRange i.2)
  refine ⟨_,_,as,rs,enc,fun i y x => f i (test.test x y),allA,?_,?_,?_,?_,correct,?_⟩
  · intro i
    exact in_pairs (full i.1) (in_pairs (List.mem_finRange i.2.1) (List.mem_finRange i.2.2))
  · simp only [as,ts,pair_length,List.length_finRange,Nat.le_refl]
  · simp only [rs,ts,pair_length,List.length_finRange]
    calc
      d*a*(ℓ*r) = d*a*r*ℓ := by ac_rfl
      _ ≤ d*a*r*m := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  · intro c hc
    apply b.rank _ ts full (RS.interpolation F z hz distinct _ _) c
    rw [Nat.mul_zero,Nat.zero_add]
    exact hc
  · intro i x
    let coords := as.map (fun k (y : Bits ((Fin d × Fin a) × Fin r)) => y k)
    let sel := fun (y : Bits ((Fin d × Fin a) × Fin r)) t => chosen repr x t y
    have atoms : ∀ t k, (fun y => sel y t k) ∈ coords := by
      intro t k
      exact List.mem_map.mpr ⟨((t,repr (some x) t),k), allA _, rfl⟩
    have h := product_terms F coords sel atoms (List.finRange d)
      (j := j) (by simpa) (f i) (additive i)
    rw [List.length_finRange] at h
    exact h

end DPF.Time
