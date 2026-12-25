import DPF.Formula

/-!
# Boolean formulas with an explicit interpreter

Leaves contain only Boolean constants or input indices. Both operands of
every gate are evaluated, including an AND with a false left operand. Each
input read, constant and binary gate counts as one node visit.
-/
namespace DPF.Time

inductive Formula (I : Type) where
  | var (i : I)
  | const (c : Bool)
  | xor (a b : Formula I)
  | and (a b : Formula I)
  deriving Repr

namespace Formula
variable {I J : Type}

/-- Count occurrences, including repeated reads of the same input bit. -/
def leaves : Formula I → Nat
  | .var _ | .const _ => 1
  | .xor a b | .and a b => a.leaves + b.leaves

/-- Return the output bit and the number of nodes visited. -/
def run : Formula I → (I → Bool) → Bool × Nat
  | .var i, read => (read i, 1)
  | .const c, _ => (c, 1)
  | .xor a b, read =>
    let x := a.run read
    let y := b.run read
    (x.1 ^^ y.1, x.2 + y.2 + 1)
  | .and a b, read =>
    let x := a.run read
    let y := b.run read
    (x.1 && y.1, x.2 + y.2 + 1)

/-- This exact count is independent of the input bits. -/
theorem visits (F : Formula I) (read : I → Bool) :
    (F.run read).2 + 1 = 2 * F.leaves := by
  induction F with
  | var | const => rfl
  | xor a b ha hb | and a b ha hb =>
    simp only [run, leaves]
    omega

theorem bound (F : Formula I) {n : Nat} (h : F.leaves ≤ n) (read : I → Bool) :
    (F.run read).2 ≤ 2*n := by
  have := F.visits read
  omega

/-- A change of input indices leaves the tree structure intact. -/
def rename (g : I → J) : Formula I → Formula J
  | .var i => .var (g i)
  | .const c => .const c
  | .xor a b => .xor (a.rename g) (b.rename g)
  | .and a b => .and (a.rename g) (b.rename g)

@[simp] theorem rename_leaves (F : Formula I) (g : I → J) :
    (F.rename g).leaves = F.leaves := by
  induction F <;> simp_all only [rename, leaves]

theorem run_rename (F : Formula I) (g : I → J) (read : J → Bool) :
    (F.rename g).run read = F.run (read ∘ g) := by
  induction F <;> simp_all only [rename, run, Function.comp_apply]

end Formula

variable {U I : Type} {B : (U → Bool) → Prop} {n : Nat} {f : U → Bool}

/-- Replace every certified read by one index in the declared input set. -/
theorem Cost.formula (cost : Cost B n f) (read : U → I → Bool)
    (atom : ∀ g, B g → ∃ i, ∀ u, read u i = g u) :
    ∃ F : Formula I, F.leaves ≤ n ∧ ∀ u, (F.run (read u)).1 = f u := by
  induction cost with
  | const c => exact ⟨.const c, Nat.le_refl _, fun _ => rfl⟩
  | read h =>
    obtain ⟨i, hi⟩ := atom _ h
    exact ⟨.var i, Nat.le_refl _, hi⟩
  | xor _ _ ha hb =>
    obtain ⟨a, sa, ra⟩ := ha
    obtain ⟨b, sb, rb⟩ := hb
    refine ⟨.xor a b, Nat.add_le_add sa sb, fun u => ?_⟩
    simp only [Formula.run, ra, rb]
  | and _ _ ha hb =>
    obtain ⟨a, sa, ra⟩ := ha
    obtain ⟨b, sb, rb⟩ := hb
    refine ⟨.and a b, Nat.add_le_add sa sb, fun u => ?_⟩
    simp only [Formula.run, ra, rb]
  | more _ h ih =>
    obtain ⟨a, sa, ra⟩ := ih
    exact ⟨a, Nat.le_trans sa h, ra⟩

/-- The same concrete formula works for every valuation of the input. -/
theorem realize (cost : Cost B n f) (read : U → I → Bool)
    (atom : ∀ g, B g → ∃ i, ∀ u, read u i = g u) :
    ∃ F : Formula I, F.leaves ≤ n ∧ ∀ u,
      (F.run (read u)).1 = f u ∧ (F.run (read u)).2 ≤ 2*n := by
  obtain ⟨F, size, correct⟩ := cost.formula read atom
  exact ⟨F, size, fun u => ⟨correct u, F.bound size (read u)⟩⟩

end DPF.Time
