import DPF.FortyNine

/-!
# The 49 percent theorem with bit-string keys

Here the sampler takes exactly r independent fair bits. Every party receives
exactly b N bits after padding, and its evaluation function depends only
on its index, its own key and the public query.
-/
namespace DPF.FortyNine

/-- Write the separating coordinates in order, then pad the key with zeros.
A bit string outside the image always evaluates to false. -/
private theorem encodeKey {A X : Type} {n : Nat} (h : Pack A n) (eval : A → X → Bool) :
    ∃ (pack : A → Fin n → Bool) (run : (Fin n → Bool) → X → Bool),
      ∀ k, run (pack k) = eval k := by
  classical
  obtain ⟨tests, len, sep⟩ := h
  let pack := fun (k : A) (i : Fin n) =>
    if hi : i.val < tests.length then tests[i.val] k else false
  have inj (x y : A) (he : pack x = pack y) : x = y := by
    apply sep x y
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have e := congrFun he (⟨j, Nat.lt_of_lt_of_le hj len⟩ : Fin n)
    simpa only [pack, dite_eq_left hj] using e
  refine ⟨pack, fun w => if hw : ∃ k, pack k = w then eval hw.choose else fun _ => false, ?_⟩
  intro k
  have hk : ∃ a, pack a = pack k := ⟨k, rfl⟩
  simp only [dite_eq_left hk, inj _ _ hk.choose_spec]

/-- Each random coordinate must occur exactly once in the new tape. -/
private theorem distinct {I : Type} (xs : List I) :
    ∃ ys : List I, ys.Nodup ∧ xs ⊆ ys := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, incl⟩ := ih
    by_cases hx : x ∈ ys
    · exact ⟨ys, nd, List.cons_subset.mpr ⟨hx, incl⟩⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨hx, nd⟩, List.cons_subset_cons _ incl⟩

/-- Reindex a finite cube by an initial segment of the natural numbers. -/
private theorem tape {C : Type} (h : Uniform C) :
    ∃ (r : Nat) (enc : C → Fin r → Bool) (dec : (Fin r → Bool) → C),
      (∀ c, dec (enc c) = c) ∧ (∀ w, enc (dec w) = w) := by
  obtain ⟨I, is, write, read, full, left, right⟩ := h
  obtain ⟨xs, nd, sub⟩ := distinct is
  have index (i : I) := List.mem_iff_get.mp (sub (full i))
  let pos : I → Fin xs.length := fun i => (index i).choose
  have get (i : I) : xs.get (pos i) = i := (index i).choose_spec
  have back (j : Fin xs.length) : pos (xs.get j) = j :=
    Fin.ext (nd.getElem_inj.mp (get (xs.get j)))
  refine ⟨xs.length, fun c j => write c (xs.get j), fun w => read (fun i => w (pos i)), ?_, ?_⟩
  · intro c
    simp only [get, left]
  · intro w
    funext j
    simp only [right, back]

/-- Perfect correctness holds for every tape. For any two secrets and
any allowed coalition, a single permutation of the tapes matches the
coalition's entire tuple of keys, hence the two views are identically
distributed under the uniform measure. -/
theorem bitKeys (d : Nat) :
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
              ∀ w i, B i = true → Gen v (π.fwd w) i = Gen u w i := by
  obtain ⟨b, small, schemes⟩ := family d
  refine ⟨b, small, ?_⟩
  intro N p hp upper
  obtain ⟨s, uniform, correct, hide, packed⟩ := schemes N p hp upper
  obtain ⟨r, enc, dec, left, right⟩ := tape uniform
  have keys (i : Fin p) := encodeKey (packed i) (s.eval i)
  let pack := fun i => (keys i).choose
  let run := fun i => (keys i).choose_spec.choose
  have ok (i : Fin p) (k : s.Key i) : run i (pack i k) = s.eval i k :=
    (keys i).choose_spec.choose_spec k
  refine ⟨r, fun u w i => pack i (s.gen u (dec w) i), run, ?_, ?_⟩
  · intro u w x
    simp only [ok]
    exact correct u (dec w) x
  · intro B size u v
    obtain ⟨e, he⟩ := hide B size u v
    let π : Shuffle (Fin r → Bool) := {
      fwd w := enc (e.fwd (dec w))
      bwd w := enc (e.bwd (dec w))
      left w := by rw [left, e.left, right]
      right w := by rw [left, e.right, right] }
    refine ⟨π, ?_⟩
    intro w i hi
    simp only [π, left, he _ i hi]

end DPF.FortyNine
