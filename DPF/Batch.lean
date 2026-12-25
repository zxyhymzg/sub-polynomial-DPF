import DPF.Online

/-!
# From per-bit formulas to total online work

Generation samples one fair bit per tape coordinate, then runs every
formula for the requested secret. The nonuniform table size counts each
formula once, including both payloads and every public query. This measure
counts nodes and does not include the work of constructing the table.
-/
namespace DPF.Time
open Gate

def RunsIn (N p t b time : Nat) : Prop :=
  ∃ n, Online N p t b n ∧ n + p*b*(2*n) ≤ time ∧ 2*n ≤ time ∧
    (2*N*p*b + N*p)*(2*n) ≤ time

variable {I : Type} {N p t b n S : Nat}
  (gen : (Fin N × Bool) → Fin p → Fin b → Formula I)
  (eval : Fin p → Fin N → Formula (Fin b))

/-- Run all key-bit formulas on one shared tape. -/
def genNodes (u : Fin N × Bool) (w : Bits I) :=
  budget (List.finRange p) fun i =>
    budget (List.finRange b) fun j => ((gen u i j).run w).2

/-- Count every formula in the public table once. The interpreter visits
all nodes, so the inputs in these counts may be chosen arbitrarily. -/
def tableNodes (w : (Fin N × Bool) → Bits I) (k : Fin p → Fin N → Bits (Fin b)) :=
  (budget [false,true] fun β =>
    budget (List.finRange N) fun x => genNodes gen (x,β) (w (x,β))) +
  (budget (List.finRange N) fun x =>
    budget (List.finRange p) fun i => ((eval i x).run (k i x)).2)

theorem sumBound {m d : Nat} {f : Fin m → Nat} (h : ∀ i, f i ≤ d) :
    budget (List.finRange m) f ≤ m*d := by
  have aux (xs : List (Fin m)) : budget xs f ≤ xs.length*d := by
    induction xs with
    | nil => simp [budget]
    | cons i xs ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ d]
      exact Nat.add_le_add (h i) ih
  simpa only [List.length_finRange] using aux (List.finRange m)

/-- These are the actual sums of node visits bounded by the three
inequalities in RunsIn. Sampling is charged once per generation. -/
theorem counts (is : List I) (tape : is.length ≤ n)
    (hg : ∀ u i j, (gen u i j).leaves ≤ n ∧ ∀ w, ((gen u i j).run w).2 ≤ 2*n)
    (he : ∀ i x, (eval i x).leaves ≤ n ∧ ∀ k, ((eval i x).run k).2 ≤ 2*n) :
    (∀ u w, is.length + genNodes gen u w ≤ n + p*b*(2*n)) ∧
    (∀ i x k, ((eval i x).run k).2 ≤ 2*n) ∧
    (∀ w k, tableNodes gen eval w k ≤ (2*N*p*b + N*p)*(2*n)) := by
  have one (u : Fin N × Bool) (w : Bits I) : genNodes gen u w ≤ p*b*(2*n) := by
    rw [Nat.mul_assoc p b]
    exact sumBound (fun i => sumBound (fun j => (hg u i j).2 w))
  refine ⟨fun u w => Nat.add_le_add tape (one u w), fun i x => (he i x).2, ?_⟩
  intro w k
  have each (β : Bool) :
      budget (List.finRange N) (fun x => genNodes gen (x,β) (w (x,β))) ≤ N*(p*b*(2*n)) :=
    sumBound fun x => one (x,β) _
  unfold tableNodes
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc (2*N) p b, Nat.mul_assoc (2*N) (p*b), Nat.mul_assoc 2 N, Nat.two_mul]
    change _ + (_ + 0) ≤ _
    rw [Nat.add_zero]
    exact Nat.add_le_add (each false) (each true)
  · rw [Nat.mul_assoc N p]
    exact sumBound fun x => sumBound fun i => (he i x).2 _

/-- A single polynomial bounds the whole generator, one local evaluation,
and the complete collection of formulas for all inputs. -/
theorem batch (hN : N ≤ S) (hp : p ≤ S) (hb : b ≤ S) (hs : 4 ≤ S)
    (run : Online N p t b (S^8)) : RunsIn N p t b (S^14) := by
  have pair : S*S ≤ S^3 := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have big : 6 ≤ S^3 := Nat.le_trans (show 6 ≤ 4^3 by decide) (Nat.pow_le_pow_left hs _)
  have slack : 6*S^3 ≤ S^6 :=
    Nat.le_trans (Nat.mul_le_mul_right _ big) (by rw [← Nat.pow_add]; exact Nat.le_refl _)
  have pb := Nat.le_trans (Nat.mul_le_mul hp hb) pair
  have np := Nat.le_trans (Nat.mul_le_mul hN hp) pair
  have triple : 2*N*p*b ≤ 2*S^3 := by
    rw [Nat.mul_assoc 2 N p, Nat.mul_assoc 2 (N*p), Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN hp) hb)
  refine ⟨S^8,run,?_,?_,?_⟩
  · rw [← Nat.mul_assoc (p*b), Nat.add_comm, ← Nat.succ_mul, Nat.pow_add S 6 8]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.pow_add S 6 8]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [← Nat.mul_assoc, Nat.pow_add S 6 8]
    exact Nat.mul_le_mul_right _ (by omega)

end DPF.Time
