import DPF.PolynomialTime
import DPF.FixedTape

/-!
# Fixed Boolean formulas for the whole computation

The count includes every selector, every random bit, every generated
key bit and one evaluation at every party. The formulas take one-hot
addresses and ordinary Boolean vectors as input. Their wiring depends
only on the public parameters.
-/
namespace DPF.Time

/-- Concrete formulas on finite binary inputs. The same formulas satisfy
the cost bound on arbitrary inputs and the DPF laws on encoded addresses. -/
def Bounded (N p t b time : Nat) : Prop :=
  ∃ (r : Nat)
    (gen : Fin p → Fin b → Formula ((Fin N × Bool) ⊕ Fin r))
    (eval : Fin p → Formula (Fin N ⊕ Fin b)),
    (∀ w (k : Fin p → (Fin N ⊕ Fin b) → Bool), r +
      (budget (List.finRange p) fun i =>
        budget (List.finRange b) fun j => ((gen i j).run w).2) +
      (budget (List.finRange p) fun i => ((eval i).run (k i)).2) ≤ time) ∧
    let Gen := fun u (w : Fin r → Bool) i j => ((gen i j).run (selectorBits u w)).1
    let Eval := fun i (k : Fin b → Bool) x => ((eval i).run (selectorBits x k)).1
    (∀ u w x, total (List.finRange p) (fun i => Eval i (Gen u w i) x) = point u x) ∧
    ∀ B : Fin p → Bool, ((List.finRange p).filter B).length ≤ t →
      ∀ u v, ∃ π : Shuffle (Fin r → Bool), ∀ w i, B i = true →
        Gen v (π.fwd w) i = Gen u w i

variable {N p t b n T : Nat}

private theorem nonempty {I : Type} (F : Formula I) : 1 ≤ F.leaves := by
  induction F with
  | var | const => exact Nat.le_refl _
  | xor a b ih _ | and a b ih _ => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem mux_bound {a : Nat} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    2*(a*(n+1)+1) ≤ 3*(a*(2*n)) := by
  have h : 1 ≤ a*n := Nat.mul_le_mul ha hn
  have g : a ≤ a*n := by simpa using Nat.mul_le_mul_left a hn
  rw [Nat.mul_add a n 1, Nat.mul_one, Nat.mul_left_comm a 2 n]
  omega

/-- Selecting the entry explicitly costs only a constant factor over the
size bound on the whole table. No runtime table lookup is assumed. -/
theorem RunsIn.bounded (run : RunsIn N p t b T) (hN : 1 ≤ N) (hp : 1 ≤ p) :
    Bounded N p t b (4*T) := by
  obtain ⟨n,online,hgen,_,table⟩ := run
  have hn : 1 ≤ n := by
    obtain ⟨_,_,_,eval,_,_,_,_,he,_⟩ := online
    exact Nat.le_trans (nonempty _) (he ⟨0,hp⟩ ⟨0,hN⟩).1
  obtain ⟨r,gen,eval,hr,hg,he,correct,hide⟩ := online.fixed.indexed
  refine ⟨r,gen,eval,?_,correct,hide⟩
  intro w k
  have genCost (i : Fin p) (j : Fin b) :
      ((gen i j).run w).2 ≤ 3*(2*N*(2*n)) :=
    Nat.le_trans ((hg i j).2 w) (mux_bound (by omega) hn)
  have evalCost (i : Fin p) :
      ((eval i).run (k i)).2 ≤ 3*(N*(2*n)) :=
    Nat.le_trans ((he i).2 _) (mux_bound hN hn)
  apply Nat.le_trans (Nat.add_le_add
    (Nat.add_le_add hr (sumBound fun i => sumBound (genCost i))) (sumBound evalCost))
  have eg : p*(b*(3*(2*N*(2*n)))) = 3*((2*N*p*b)*(2*n)) := by ac_rfl
  have ee : p*(3*(N*(2*n))) = 3*((N*p)*(2*n)) := by ac_rfl
  rw [eg,ee]
  rw [Nat.add_mul] at table
  omega

/-- All positive domain sizes with one common subpolynomial key bound.
The polynomial includes the work of selecting both addresses. -/
theorem fixedFamily (k : Nat) :
    ∃ (b : Nat → Nat) (M : Nat),
      (∀ n : Nat, ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → (b N)^n ≤ N) ∧
      ∀ N p : Nat, 1 ≤ N → 1 ≤ p → p ≤ N^k →
        Bounded N p (FortyNine.threshold p) (b N) (4*(max M N)^((k+2)*14)) := by
  obtain ⟨b,M,small,run⟩ := family k
  exact ⟨b,M,small,fun N p hN hp le => (run N p hp le).bounded hN hp⟩

end DPF.Time
