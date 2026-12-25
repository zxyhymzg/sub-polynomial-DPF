import DPF
import Lean

/-!
Check both theorem types and dependencies. The example restates the target
directly in terms of bit strings. An extra assumption on the imported theorem
would prevent it from elaborating. The final check also rejects any unexpected
axiom reachable from the named results.
-/
open DPF

example (d : Nat) :
    ∃ b : Nat → Nat,
      (∀ n : Nat, ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → (b N)^n ≤ N) ∧
      ∀ N p : Nat, 1 ≤ p → p ≤ N^d →
        ∃ (r : Nat)
          (Gen : (Fin N × Bool) → (Fin r → Bool) → Fin p → (Fin (b N) → Bool))
          (Eval : Fin p → (Fin (b N) → Bool) → Fin N → Bool),
          (∀ u w x, total (List.finRange p) (fun i => Eval i (Gen u w i) x) =
            (u.2 && decide (u.1 = x))) ∧
          ∀ B : Fin p → Bool, ((List.finRange p).filter B).length ≤ 49*p/100 →
            ∀ u v, ∃ π : Shuffle (Fin r → Bool),
              ∀ w i, B i = true → Gen v (π.fwd w) i = Gen u w i :=
  FortyNine.bitKeys d

#check Direct.subpolynomial
#check RS.subpolynomial
#check FortyNine.family
#check FortyNine.bitKeys
-- This separate result has an explicit AG.Tower parameter.
#check DPF.Main.subpolynomial

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``DPF.Scheme.fibers, ``DPF.Shift.tower, ``DPF.Gate.private_view,
                ``DPF.Plan.private_tree, ``DPF.Five.subpolynomial, ``DPF.short_tree,
                ``DPF.Direct.subpolynomial, ``DPF.Direct.quadratic, ``DPF.Placement.place,
                ``DPF.BinaryField.exists_field, ``DPF.RS.interpolate, ``DPF.RS.stage,
                ``DPF.RS.subpolynomial, ``DPF.FortyNine.subpolynomial,
                ``DPF.FortyNine.family, ``DPF.FortyNine.linear, ``DPF.FortyNine.bitKeys,
                ``DPF.Main.subpolynomial] do
    let axs ← collectAxioms decl
    let extra := axs.filter (fun n => !allowed.contains n)
    unless extra.isEmpty do
      throwError "{decl} uses unexpected axioms {extra}"
    logInfo m!"{decl} uses {axs}"
