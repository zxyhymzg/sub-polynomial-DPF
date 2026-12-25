import DPF.Walsh

/-!
Small bias from the field sampler. No polynomial library is needed:
a monic polynomial is represented by its Horner expansion. Counting
distinct roots proceeds by synthetic division at the first root.
-/
namespace DPF.Bias
open Lean.Grind DPF.Walsh DPF.Sampler
open DPF.Walsh.Cube

variable {K : Type} [Field K] {n d : Nat}

inductive Monic : Nat → (K → K) → Prop
  | one : Monic 0 (fun _ => 1)
  | step {d : Nat} {q : K → K} :
      Monic d q → (a : K) → Monic (d+1) (fun x => a+x*q x)

theorem divide {p : K → K} (hp : Monic (d+1) p) (r : K) :
    ∃ q : K → K, Monic d q ∧ ∀ x, p x = p r + (x-r)*q x := by
  induction d generalizing p with
  | zero =>
    cases hp with
    | step h a =>
      cases h
      refine ⟨_,Monic.one,?_⟩
      intro x; grind
  | succ d ih =>
    cases hp with
    | @step _ f h a =>
      obtain ⟨q,hq,he⟩ := ih h
      refine ⟨_,Monic.step hq (f r),?_⟩
      intro x
      have := he x
      grind

theorem roots {p : K → K} (hp : Monic d p) (l : List K) (hl : l.Nodup)
    (hr : ∀ x ∈ l, p x = 0) : l.length ≤ d := by
  induction d generalizing p l with
  | zero =>
    cases hp
    cases l with
    | nil => exact Nat.le_refl _
    | cons x xs =>
      have := hr x (by simp)
      exact False.elim (Field.zero_ne_one (α := K) this.symm)
  | succ d ih =>
    cases l with
    | nil => simp
    | cons r l =>
      obtain ⟨q,hq,he⟩ := divide hp r
      obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hl
      have h₃ := hr r (by simp)
      have h₄ : ∀ x ∈ l, q x = 0 := by
        intro x hx
        have h₅ := hr x (by simp [hx])
        have h₆ := he x
        have h₇ : x-r ≠ 0 := by
          intro h
          have hxr : x=r := by grind
          exact h₁ (hxr ▸ hx)
        have := Field.mul_inv_cancel h₇
        grind
      rw [List.length_cons]
      exact Nat.succ_le_succ (ih hq l h₂ h₄)

def poly : {n : Nat} → Cube n → K → K
  | 0, pt, _ => 0
  | _+1, bit b w, x => (if b then 1 else 0) + x * poly w x

theorem poly_origin (n : Nat) (x : K) : poly (origin n) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [origin, poly, ih]; simp; grind

theorem poly_monic (w : Cube n) (hw : w ≠ origin n) :
    ∃ d, d < n ∧ Monic d (poly w : K → K) := by
  induction w with
  | pt => exact False.elim (hw rfl)
  | @bit n b w ih =>
    by_cases h : w = origin n
    · subst w
      cases b with
      | false => exact False.elim (hw rfl)
      | true =>
        have he : (poly (bit true (origin n)) : K → K) = (fun _ => 1) := by
          funext x
          rw [poly,poly_origin]; simp; grind
        exact ⟨0, by omega, he.symm ▸ Monic.one⟩
    · obtain ⟨d,hd,hq⟩ := ih h
      exact ⟨d+1,by omega,Monic.step hq (if b then 1 else 0)⟩

/-- Enumerating the finite field, plus any nonzero additive functional to
F₂. There is no small-bias assumption or root bound in this interface. -/
structure FieldData (K : Type) [Field K] where
  all : List K
  nodup : all.Nodup
  exhaustive : ∀ x, x ∈ all
  chi : K → Bool
  additive : ∀ x y, chi (x+y) = (chi x ^^ chi y)
  nonzero : ∃ x, chi x = true

namespace FieldData

variable (A : FieldData K)

def word : (n : Nat) → K → K → Cube n
  | 0, _, _ => pt
  | n+1, c, a => bit (A.chi c) (word n (c*a) a)

def shifts (n : Nat) := A.all.flatMap fun a => A.all.map fun c => A.word n c a

theorem shifts_length (n : Nat) : (A.shifts n).length = A.all.length * A.all.length := by
  have aux (l : List K) :
      (l.flatMap fun a => A.all.map fun c => A.word n c a).length =
      l.length * A.all.length := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  exact aux _

theorem chi_zero : A.chi 0 = false := by
  have h := A.additive 0 0
  rw [Semiring.add_zero] at h
  cases hc : A.chi 0 <;> grind

def char (a : K) : Rat := if A.chi a then -1 else 1

theorem char_zero : A.char 0 = 1 := by rw [char, A.chi_zero]; rfl

theorem char_mul (a b : K) : A.char (a+b) = A.char a*A.char b := by
  unfold char
  rw [A.additive]
  cases A.chi a <;> cases A.chi b <;> simp <;> grind

theorem evaluate (w : Cube n) (c a : K) :
    sign w (A.word n c a) = A.char (c * poly w a) := by
  induction w generalizing c with
  | pt => rw [word,sign,poly,Semiring.mul_zero,A.char_zero]
  | bit b w ih =>
    rw [word, sign, ih, poly, Semiring.left_distrib, ← Semiring.mul_assoc, A.char_mul]
    cases b with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Semiring.mul_zero, A.char_zero]; grind
    | true =>
      simp only [Bool.true_and, ↓reduceIte, Semiring.mul_one]
      unfold char
      cases A.chi c <;> simp <;> grind

omit [Field K] in
private theorem sum_perm {xs ys : List K} (h : xs.Perm ys) (f : K → Rat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap => simp only [total,List.map_cons,List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem translated (t : K) :
    (A.all.map (fun c => c+t)).Perm A.all := by
  have hn : (A.all.map (fun c => c+t)).Nodup :=
    List.Pairwise.map _ (by intro a b h he; exact h (by grind)) A.nodup
  apply (List.perm_ext_iff_of_nodup hn A.nodup).2
  intro a
  constructor
  · intro _; exact A.exhaustive a
  · intro _
    exact List.mem_map.mpr ⟨a-t,A.exhaustive _,by grind⟩

theorem vanishes (z : K) (hz : z ≠ 0) :
    total A.all (fun c => A.char (c*z)) = 0 := by
  obtain ⟨v,hv⟩ := A.nonzero
  let t := v * Inv.inv z
  have ht : t*z = v := by
    have := Field.mul_inv_cancel hz
    unfold t; grind
  have hp : A.char v = -1 := by rw [char, hv]; rfl
  have he := sum_perm (A.translated t) (fun c => A.char (c*z))
  rw [total_mapped] at he
  have he' : total A.all (fun c => A.char ((c+t)*z)) =
      (-1)*total A.all (fun c => A.char (c*z)) := by
    rw [total_mul]
    apply total_congr
    intro c
    rw [Semiring.right_distrib, ht, A.char_mul, hp]
    grind
  grind

private theorem flat_total {α β : Type} (l : List α) (f : α → List β) (g : β → Rat) :
    total (l.flatMap f) g = total l (fun a => total (f a) g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *
    rw [ih]

/-- Sum of the signs is exactly field size times the number of roots.
Distinct roots are counted only once because all is duplicate-free. -/
theorem character_sum [DecidableEq K] (w : Cube n) :
    total (A.shifts n) (sign w) =
    ((A.all.filter fun a => decide (poly w a = 0)).length : Rat) * A.all.length := by
  rw [shifts, flat_total]
  have aux (l : List K) :
      total l (fun a => total (A.all.map fun c => A.word n c a) (sign w)) =
      ((l.filter fun a => decide (poly w a = 0)).length : Rat) * A.all.length := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have hcons (f : K → Rat) : total (a::l) f = f a + total l f := rfl
      rw [hcons, ih, total_mapped, List.filter_cons]
      simp only [A.evaluate]
      by_cases h : poly w a = 0
      · simp only [h, Semiring.mul_zero, A.char_zero, decide_true, ↓reduceIte,
          total_const, List.length_cons]
        grind
      · rw [A.vanishes _ h]
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        grind
  exact aux A.all

theorem positive (n : Nat) : 0 < (A.shifts n).length := by
  have hp : 0 < A.all.length := List.length_pos_of_mem (A.exhaustive 0)
  rw [A.shifts_length]
  exact Nat.mul_pos hp hp

/-- The assumption n-1 ≤ ε |K| is precisely the field-size condition.
The factors |K| are the actual lengths of the chosen finite enumerations. -/
theorem bias [DecidableEq K] {e : Rat} (big : ((n-1:Nat):Rat) ≤ e*A.all.length) :
    Biased (A.shifts n) e := by
  intro w hw
  obtain ⟨d,hd,hp⟩ := poly_monic (K := K) w hw
  let rs := A.all.filter fun a => decide (poly w a = 0)
  have hn : rs.Nodup := List.Nodup.sublist List.filter_sublist A.nodup
  have hr : rs.length ≤ d := roots hp rs hn (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have hl := Rat.natCast_le_natCast.mpr (show rs.length ≤ n-1 by omega)
  have hq := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hl big)
    (Rat.natCast_nonneg (a := A.all.length))
  have hz := Rat.mul_nonneg (Rat.natCast_nonneg (a := rs.length))
    (Rat.natCast_nonneg (a := A.all.length))
  rw [A.character_sum, A.shifts_length, Rat.natCast_mul]
  change -((A.all.length:Rat)*A.all.length*e) ≤ (rs.length:Rat)*A.all.length ∧
    (rs.length:Rat)*A.all.length ≤ (A.all.length:Rat)*A.all.length*e
  grind

/-- A supplied list of field elements and additive functional generates
the numerical step expected by the depth and final bad-count proofs. -/
def samplerRound [DecidableEq K] {e x y : Rat}
    (big : ((n-1:Nat):Rat) ≤ e*A.all.length) (f : Cube n → Bool)
    (hx : total (nodes n) (fun z => flag (f z)) = (nodes n).length*x)
    (hy : badCount (A.shifts n) f =
      ((A.shifts n).length:Rat)*(A.shifts n).length*(nodes n).length*y) :
    Round x y e :=
  Walsh.round (A.positive n) (A.bias big) f hx hy

end FieldData
end DPF.Bias
