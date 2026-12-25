import DPF.RSCode
import DPF.Combine

/-!
# Shamir sharing of the address digits

Interpolation at zero and every marked position supplies the rank needed
for privacy. Reconstruction follows from the zero bound for a product of
at most D polynomials. The decoder uses a binary linear functional.
-/
namespace DPF.RS
open AG Size Gate

theorem interpolation {K : Type} [Lean.Grind.Field K] {m r : Nat}
    (F : BinaryField K r) (z : Option (Fin m) → K) (hz : z none = 0)
    (inj : ∀ i j, z i = z j → i = j) (ℓ D : Nat) :
    (code F z hz inj ℓ D).Interpolation := by
  intro b hb v
  let xs := (List.finRange m).filter b
  let l : List (Option (Fin m)) := none :: xs.map some
  have nd : l.Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact Divisor.nodup_map _ (fun _ _ e => Option.some.inj e) _
      ((List.nodup_finRange m).filter b)
  let y : Option (Fin m) → K := fun i => i.elim 0 (fun j => F.read (v j))
  obtain ⟨p,hp,he⟩ := interpolate l nd z inj y
  have hl : l.length - 1 ≤ 1*ℓ := by
    change 2*0 + xs.length ≤ ℓ at hb
    simp only [l,List.length_cons,List.length_map]
    omega
  refine ⟨fun i => F.write (p (z i)),⟨p,hp.mono hl,fun _ => rfl⟩,?_,?_⟩
  · change F.write (p (z none)) = zero
    rw [he none (by simp [l])]
    exact F.map_zero
  · intro i hi
    have h : i ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
    change F.write (p (z (some i))) = v i
    rw [he (some i) (by simp [l,h])]
    exact F.right _

/-- A single public layout, with secret sharing across its roots. -/
theorem stage {X P K : Type} [Lean.Grind.Field K] [DecidableEq P] [DecidableEq X]
    {S C h t j m D r d b : Nat} {γ x ε : Rat}
    (F : BinaryField K r) (room : m+1 ≤ 2^r)
    (ps : List P) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (limits : Size.Layout (V S) h ps.length m) (eqD : limits.D = D)
    (stop : Asymptotic.Choice S C h ps.length t D γ x)
    (over : 2*(ps.length:Rat) ≤ γ*limits.n₀)
    (src : Placement.Inputs limits ε)
    (pos : 0 < D) (levels : 2*h ≤ j) (jpos : 1 ≤ j) (height : j+1 ≤ 2^(V S))
    (width : d*r ≤ Shift.width j) (small : d*b ≤ D) (abc : b ≤ 2^r)
    (repr : Option X → Fin d → Fin b) (inj : ∀ u v, repr u = repr v → u = v) :
    ∃ scheme : Scheme P (X × Bool) X, IsDPF ps t (General.cost (V S) h) scheme := by
  subst D
  let ℓ := m/(4*limits.D)
  have mm : 0 < m := Nat.lt_of_lt_of_le (limits.nonempty h (Nat.le_refl _)) limits.long
  have bd : limits.D * ℓ < m := by
    have h₀ := Nat.mul_div_le m (4*limits.D)
    rw [Nat.mul_assoc] at h₀
    unfold ℓ; omega
  obtain ⟨z,hz,distinct⟩ := F.points room
  obtain ⟨letter,unique⟩ := F.inject abc
  let a := code F z hz distinct ℓ limits.D
  let g : Grid a X (Fin d) (Fin b) K := {
    digits := List.finRange d
    digitsFull := List.mem_finRange
    abc := List.finRange b
    abcFull := List.mem_finRange
    small := by simpa
    repr := repr
    inj := inj
    letter := letter
    distinct := unique
    write := F.write
    read := F.read
    read_write := F.left
    write_one := rfl
    write_zero := F.map_zero
    affine := fun f hf => affine F z f hf }
  have sm : ∀ c : Fin m → Bool, (a.ids.filter c).length ≤ ℓ → g.enc.Rank c := by
    intro c hc
    apply a.rank g.embed g.digits g.digitsFull (interpolation F z hz distinct _ _)
    simpa using hc
  refine from_grid ps nd all limits stop over src pos a (List.nodup_finRange m)
    g bd sm (pairs (List.finRange ℓ) (List.finRange r))
    (fun w => in_pairs (List.mem_finRange w.1) (List.mem_finRange w.2))
    levels jpos height ?_
  have len (xs : List (Fin d)) : (pairs xs (List.finRange r)).length = xs.length*r := by
    unfold pairs
    induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
  change (pairs (List.finRange d) (List.finRange r)).length ≤ Shift.width j
  rwa [len,List.length_finRange]

end DPF.RS
