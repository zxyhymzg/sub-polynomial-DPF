import Std

/-!
Univariate polynomials over a field, represented by a fixed number of
coefficients in ascending order. A function has degree at most n when
some vector of n+1 coefficients evaluates to it at every field element.
-/
namespace DPF.RS
open Lean.Grind

variable {K : Type} [Field K]

def eval : {n : Nat} → (Fin n → K) → K → K
  | 0, _, _ => 0
  | _+1, c, x => c 0 + x * eval (fun j => c j.succ) x

def Low (d : Nat) (p : K → K) : Prop :=
  ∃ c : Fin (d+1) → K, ∀ x, eval c x = p x

variable {n m : Nat} {p q : K → K}

theorem eval_add {n : Nat} (c d : Fin n → K) (x : K) :
    eval (fun j => c j + d j) x = eval c x + eval d x := by
  induction n with
  | zero => simp only [eval, Semiring.add_zero]
  | succ n ih =>
    simp only [eval]
    rw [ih (fun j => c j.succ) (fun j => d j.succ)]
    grind

theorem eval_scale {n : Nat} (a : K) (c : Fin n → K) (x : K) :
    eval (fun j => a * c j) x = a * eval c x := by
  induction n with
  | zero => simp only [eval, Semiring.mul_zero]
  | succ n ih =>
    simp only [eval]
    rw [ih (fun j => c j.succ)]
    grind

theorem Low.add (hp : Low n p) (hq : Low n q) :
    Low n (fun x => p x + q x) := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hq
  exact ⟨fun j => c j + d j, fun x => by rw [eval_add,hc,hd]⟩

theorem Low.scale (hp : Low n p) (a : K) : Low n (fun x => a * p x) := by
  obtain ⟨c,hc⟩ := hp
  exact ⟨fun j => a * c j, fun x => by rw [eval_scale,hc]⟩

/-- Prepend a coefficient, raising the degree budget by one. -/
theorem Low.step (hp : Low n p) (a : K) :
    Low (n+1) (fun x => a + x * p x) := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨Fin.cases a c, ?_⟩
  intro x
  rw [eval]
  simp only [Fin.cases_zero,Fin.cases_succ,hc]

theorem Low.xmul (hp : Low n p) : Low (n+1) (fun x => x * p x) := by
  have e : (fun x => (0 : K) + x * p x) = (fun x => x * p x) := by
    funext x
    grind
  exact e ▸ hp.step 0

theorem Low.peel (hp : Low (n+1) p) :
    ∃ (a : K) (q : K → K), Low n q ∧ p = fun x => a + x * q x := by
  obtain ⟨c,hc⟩ := hp
  let d : Fin (n+1) → K := fun j => c j.succ
  refine ⟨c 0, eval d, ⟨d,fun x => rfl⟩,?_⟩
  funext x
  exact (hc x).symm

theorem Low.base (hp : Low 0 p) : ∃ a, p = fun _ => a := by
  obtain ⟨c,hc⟩ := hp
  refine ⟨c 0, ?_⟩
  funext x
  rw [← hc,eval,eval,Semiring.mul_zero,Semiring.add_zero]

theorem Low.const (n : Nat) (a : K) : Low n (fun _ => a) := by
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => a, ?_⟩
    intro x
    rw [eval,eval,Semiring.mul_zero,Semiring.add_zero]
  | succ _ ih =>
    simpa only [Semiring.mul_zero,Semiring.add_zero] using (ih 0).step a

theorem Low.up (hp : Low n p) : Low (n+1) p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,rfl⟩ := hp.base
    exact Low.const _ a
  | succ _ ih =>
    obtain ⟨a,f,hf,rfl⟩ := hp.peel
    exact (ih hf).step a

theorem Low.mono (hp : Low n p) (h : n ≤ m) : Low m p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact ih.up

theorem Low.affine (hp : Low n p) (c d : K) :
    Low n (fun x => c * p x + d) := (hp.scale c).add (Low.const n d)

theorem Low.var : Low 1 (fun x : K => x) := by
  simpa only [Semiring.mul_one] using (Low.const 0 (1 : K)).xmul

theorem Low.mul (hp : Low n p) (hq : Low m q) :
    Low (n+m) (fun x => p x * q x) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨c,rfl⟩ := hp.base
    rw [Nat.zero_add]
    exact hq.scale c
  | succ n ih =>
    obtain ⟨c,f,hf,rfl⟩ := hp.peel
    rw [Nat.succ_add]
    have h := ((hq.scale c).mono (show m ≤ n+m+1 by omega)).add (ih hf).xmul
    have e : (fun x => (c + x * f x) * q x) =
        (fun x => c * q x + x * (f x * q x)) := by
      funext x
      grind
    rw [e]
    exact h

/-- Synthetic division, keeping the remainder as the evaluation at r. -/
theorem Low.divide (hp : Low (n+1) p) (r : K) :
    ∃ q, Low n q ∧ ∀ x, p x = p r + (x-r) * q x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,f,hf,rfl⟩ := hp.peel
    obtain ⟨b,rfl⟩ := hf.base
    refine ⟨_,Low.const 0 b,?_⟩
    intro x
    grind
  | succ n ih =>
    obtain ⟨a,f,hf,rfl⟩ := hp.peel
    obtain ⟨q,hq,he⟩ := ih hf
    refine ⟨_,hq.step (f r),?_⟩
    intro x
    have := he x
    grind

/-- A nonzero value at the origin rules out more than n distinct roots. -/
theorem Low.roots (hp : Low n p) (l : List K) (nd : l.Nodup)
    (hz : ∀ x ∈ l, p x = 0) (hne : p 0 ≠ 0) : l.length ≤ n := by
  induction n generalizing p l with
  | zero =>
    obtain ⟨a,rfl⟩ := hp.base
    cases l with
    | nil => exact Nat.le_refl _
    | cons x xs => exact False.elim (hne (hz x (by simp)))
  | succ n ih =>
    cases l with
    | nil => simp
    | cons r l =>
      obtain ⟨q,hq,he⟩ := hp.divide r
      obtain ⟨hr,ht⟩ := List.nodup_cons.mp nd
      have hpr := hz r (by simp)
      have hq0 : q 0 ≠ 0 := by
        intro e
        exact hne (by rw [he 0,hpr,e,Semiring.mul_zero,Semiring.add_zero])
      have hz' : ∀ x ∈ l, q x = 0 := by
        intro x hx
        have hpx := hz x (List.mem_cons_of_mem _ hx)
        have hx' := he x
        have hxr : x-r ≠ 0 := by
          intro e
          have h : x = r := by grind
          exact hr (h ▸ hx)
        have := Field.mul_inv_cancel hxr
        grind
      exact Nat.succ_le_succ (ih hq l ht hz' hq0)

/-- Interpolate at distinct nodes by peeling off one node at a time.
    After fixing the value at the first node, the residual polynomial
    is divisible by the corresponding linear factor. -/
theorem interpolate {I : Type} (l : List I) (nd : l.Nodup) (z : I → K)
    (hz : ∀ i j, z i = z j → i = j) (v : I → K) :
    ∃ p : K → K, Low (l.length - 1) p ∧ ∀ i ∈ l, p (z i) = v i := by
  induction l generalizing v with
  | nil => exact ⟨_,Low.const _ 0,by simp⟩
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨_,Low.const _ (v a),?_⟩
      intro i hi
      simp at hi
      rw [hi]
    | cons b l =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
      obtain ⟨q,hq,he⟩ := ih ht (fun i => (v i - v a) * (z i - z a)⁻¹)
      have linear : Low 1 (fun x => x - z a) := by
        have e : (fun x : K => 1 * x + -z a) = (fun x => x - z a) := by
          funext x
          grind
        exact e ▸ (Low.var.affine 1 (-z a))
      refine ⟨fun x => v a + (x - z a) * q x,?_,?_⟩
      · have hlen : (a :: b :: l).length - 1 = 1 + ((b :: l).length - 1) := by
          simp only [List.length_cons]
          omega
        rw [hlen]
        exact (Low.const _ (v a)).add (linear.mul hq)
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · grind
        · have hne : z i - z a ≠ 0 := by
            intro h
            have e := hz i a (by grind)
            exact ha (e ▸ hi)
          change v a + (z i - z a) * q (z i) = v i
          rw [he i hi]
          have := Field.mul_inv_cancel hne
          grind

end DPF.RS
