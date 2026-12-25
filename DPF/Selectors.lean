import DPF.Online

/-!
# Fixed formulas with one-hot address inputs

A selector evaluates every entry, ANDs each output with its address bit,
and XORs the results. The formula itself is independent of the address.
The costs include even the entries whose address bits are false.
-/
namespace DPF.Time
open Gate

variable {A I : Type} {N p t b n : Nat}

/-- The left block has just one set bit. The right block is the original input. -/
def selectorBits [DecidableEq A] (x : A) (w : Bits I) : Bits (A ⊕ I) :=
  Sum.elim (select x) w

/-- A concrete multiplexer built solely from variables, constants, XOR and AND. -/
def Formula.mux (table : A → Formula I) : List A → Formula (A ⊕ I)
  | [] => .const false
  | a :: xs => .xor (.and ((table a).rename Sum.inr) (.var (.inl a))) (mux table xs)

theorem Formula.mux_leaves (table : A → Formula I)
    (h : ∀ x, (table x).leaves ≤ n) (xs : List A) :
    (mux table xs).leaves ≤ xs.length * (n+1) + 1 := by
  induction xs with
  | nil => simp [mux, leaves]
  | cons a xs ih =>
    simp only [mux, leaves, rename_leaves, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem Formula.mux_run [DecidableEq A] (table : A → Formula I)
    (xs : List A) (nd : xs.Nodup) (x : A) (hx : x ∈ xs) (w : Bits I) :
    ((mux table xs).run (selectorBits x w)).1 = ((table x).run w).1 := by
  let f := fun y => ((table y).run w).1
  have value (ys : List A) :
      ((mux table ys).run (selectorBits x w)).1 = total ys (fun y => f y && select x y) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [mux, run, run_rename, ih, total_cons]
      rfl
  exact (value xs).trans (singleton_sum xs x (nd.count_of_mem hx) f)

/-- One fixed formula for all N public queries. -/
theorem selectQuery (table : Fin N → Formula I) (h : ∀ x, (table x).leaves ≤ n) :
    ∃ F : Formula (Fin N ⊕ I), F.leaves ≤ N*(n+1)+1 ∧
      (∀ v, (F.run v).2 ≤ 2*(N*(n+1)+1)) ∧
      ∀ x w, (F.run (selectorBits x w)).1 = ((table x).run w).1 := by
  let xs := List.finRange N
  have size : (Formula.mux table xs).leaves ≤ N*(n+1)+1 := by
    simpa only [xs, List.length_finRange] using Formula.mux_leaves table h xs
  exact ⟨_, size, Formula.bound _ size,
    fun x => Formula.mux_run table xs (List.nodup_finRange _) x (List.mem_finRange _)⟩

private def secrets (xs : List (Fin N)) := xs.flatMap fun i => [(i,false),(i,true)]

private theorem secrets_mem (xs : List (Fin N)) (u : Fin N × Bool) :
    u ∈ secrets xs ↔ u.1 ∈ xs := by
  rcases u with ⟨x,β⟩
  cases β <;> simp [secrets, List.mem_flatMap]

private theorem secrets_nodup (xs : List (Fin N)) (nd : xs.Nodup) :
    (secrets xs).Nodup := by
  induction xs with
  | nil => simp [secrets]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp nd
    change ((x,false) :: (x,true) :: secrets xs).Nodup
    simp [List.nodup_cons, secrets_mem, hx, ih hxs]

private theorem secrets_length (xs : List (Fin N)) : (secrets xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (secrets xs).length + 2 = 2 * (xs.length + 1)
    omega

/-- One fixed formula for all N private addresses and both payloads. -/
theorem selectSecret (table : Fin N × Bool → Formula I)
    (h : ∀ u, (table u).leaves ≤ n) :
    ∃ F : Formula ((Fin N × Bool) ⊕ I), F.leaves ≤ 2*N*(n+1)+1 ∧
      (∀ v, (F.run v).2 ≤ 2*(2*N*(n+1)+1)) ∧
      ∀ u w, (F.run (selectorBits u w)).1 = ((table u).run w).1 := by
  let xs := secrets (List.finRange N)
  have size : (Formula.mux table xs).leaves ≤ 2*N*(n+1)+1 := by
    simpa only [xs, secrets_length, List.length_finRange] using Formula.mux_leaves table h xs
  have nd := secrets_nodup _ (List.nodup_finRange N)
  exact ⟨_, size, Formula.bound _ size, fun u => Formula.mux_run table xs nd u
    ((secrets_mem _ _).mpr (List.mem_finRange _))⟩

/-- The generator has one formula per key bit and the evaluator one per party.
The random tape and the number of key bits are unchanged. -/
def FixedOnline (N p t b n : Nat) : Prop :=
  ∃ (I : Type) (is : List I)
    (gen : Fin p → Fin b → Formula ((Fin N × Bool) ⊕ I))
    (eval : Fin p → Formula (Fin N ⊕ Fin b)),
    is.Nodup ∧ (∀ i, i ∈ is) ∧ is.length ≤ n ∧
    (∀ i j, (gen i j).leaves ≤ 2*N*(n+1)+1 ∧
      ∀ v, ((gen i j).run v).2 ≤ 2*(2*N*(n+1)+1)) ∧
    (∀ i, (eval i).leaves ≤ N*(n+1)+1 ∧
      ∀ v, ((eval i).run v).2 ≤ 2*(N*(n+1)+1)) ∧
    let Gen := fun u (w : Bits I) i j => ((gen i j).run (selectorBits u w)).1
    let Eval := fun i (k : Bits (Fin b)) x => ((eval i).run (selectorBits x k)).1
    (∀ u w x, total (List.finRange p) (fun i => Eval i (Gen u w i) x) = point u x) ∧
    ∀ B : Fin p → Bool, ((List.finRange p).filter B).length ≤ t →
      ∀ u v, ∃ π : Shuffle (Bits I), ∀ w i, B i = true →
        Gen v (π.fwd w) i = Gen u w i

/-- The new formulas agree pointwise on every tape. Hence the same
permutation that proves privacy for the table also works for the selectors. -/
theorem Online.fixed (run : Online N p t b n) : FixedOnline N p t b n := by
  obtain ⟨I,is,gen,eval,nd,full,size,hg,he,correct,hide⟩ := run
  let G := fun i j => selectSecret (fun u => gen u i j) (fun u => (hg u i j).1)
  let E := fun i => selectQuery (eval i) (fun x => (he i x).1)
  refine ⟨I,is,(fun i j => (G i j).choose),(fun i => (E i).choose),nd,full,size,?_,?_,?_,?_⟩
  · intro i j
    exact ⟨(G i j).choose_spec.1, (G i j).choose_spec.2.1⟩
  · intro i
    exact ⟨(E i).choose_spec.1, (E i).choose_spec.2.1⟩
  · intro u w x
    refine Eq.trans ?_ (correct u w x)
    apply congrArg (total (List.finRange p))
    funext i
    have key := funext fun j => (G i j).choose_spec.2.2 u w
    exact ((E i).choose_spec.2.2 x _).trans
      (congrArg (fun k => ((eval i x).run k).1) key)
  · intro B small u v
    obtain ⟨π, same⟩ := hide B small u v
    refine ⟨π, ?_⟩
    intro w i hi
    funext j
    exact ((G i j).choose_spec.2.2 v (π.fwd w)).trans
      ((congrFun (same w i hi) j).trans ((G i j).choose_spec.2.2 u w).symm)

end DPF.Time
