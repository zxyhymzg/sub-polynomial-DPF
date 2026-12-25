import DPF.Selectors

/-!
# Fixed formulas on numbered random bits

Use the public enumeration of random coordinates to number all variables.
The output formulas, the exact number of random bits and the node counts
are preserved by this renaming.
-/
namespace DPF.Time
open Gate

/-- One fixed formula for each generated bit and each local evaluator.
The generator uses at most n independent random bits across all outputs. -/
def Indexed (N p t b n : Nat) : Prop :=
  ∃ (r : Nat)
    (gen : Fin p → Fin b → Formula ((Fin N × Bool) ⊕ Fin r))
    (eval : Fin p → Formula (Fin N ⊕ Fin b)),
    r ≤ n ∧
    (∀ i j, (gen i j).leaves ≤ 2*N*(n+1)+1 ∧
      ∀ v, ((gen i j).run v).2 ≤ 2*(2*N*(n+1)+1)) ∧
    (∀ i, (eval i).leaves ≤ N*(n+1)+1 ∧
      ∀ v, ((eval i).run v).2 ≤ 2*(N*(n+1)+1)) ∧
    let Gen := fun u (w : Bits (Fin r)) i j => ((gen i j).run (selectorBits u w)).1
    let Eval := fun i (k : Bits (Fin b)) x => ((eval i).run (selectorBits x k)).1
    (∀ u w x, total (List.finRange p) (fun i => Eval i (Gen u w i) x) = point u x) ∧
    ∀ B : Fin p → Bool, ((List.finRange p).filter B).length ≤ t →
      ∀ u v, ∃ π : Shuffle (Bits (Fin r)), ∀ w i, B i = true →
        Gen v (π.fwd w) i = Gen u w i

theorem FixedOnline.indexed {N p t b n : Nat} (h : FixedOnline N p t b n) :
    Indexed N p t b n := by
  obtain ⟨I,is,gen,eval,nd,full,size,hg,he,correct,hide⟩ := h
  have index (i : I) := List.mem_iff_get.mp (full i)
  let pos := fun i => (index i).choose
  have get (i : I) : is.get (pos i) = i := (index i).choose_spec
  have back (j : Fin is.length) : pos (is.get j) = j :=
    Fin.ext (nd.getElem_inj.mp (get (is.get j)))
  let enc := fun (w : Bits I) (j : Fin is.length) => w (is.get j)
  let dec := fun (w : Bits (Fin is.length)) (i : I) => w (pos i)
  have left (w : Bits I) : dec (enc w) = w :=
    funext fun i => congrArg w (get i)
  have right (w : Bits (Fin is.length)) : enc (dec w) = w :=
    funext fun j => congrArg w (back j)
  let label : ((Fin N × Bool) ⊕ I) → ((Fin N × Bool) ⊕ Fin is.length) :=
    Sum.map id pos
  have inputs (u : Fin N × Bool) (w : Bits (Fin is.length)) :
      selectorBits u w ∘ label = selectorBits u (dec w) := by
    funext i
    cases i <;> rfl
  refine ⟨is.length, (fun i j => (gen i j).rename label), eval, size, ?_, he, ?_, ?_⟩
  · intro i j
    rw [Formula.rename_leaves]
    exact ⟨(hg i j).1, fun v => by rw [Formula.run_rename]; exact (hg i j).2 _⟩
  · intro u w x
    simp only [Formula.run_rename, inputs]
    exact correct u (dec w) x
  · intro B small u v
    obtain ⟨e, same⟩ := hide B small u v
    let π : Shuffle (Bits (Fin is.length)) := {
      fwd w := enc (e.fwd (dec w))
      bwd w := enc (e.bwd (dec w))
      left w := by rw [left, e.left, right]
      right w := by rw [left, e.right, right] }
    refine ⟨π, ?_⟩
    intro w i hi
    simp only [π, Formula.run_rename, inputs, left]
    exact same (dec w) i hi

end DPF.Time
