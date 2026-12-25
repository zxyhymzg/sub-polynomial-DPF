import DPF.FieldSpec

/-!
Coordinate arithmetic for the Reed–Solomon construction. A complete list
of the field gives distinct nonzero evaluation points after a translation.
-/
namespace DPF.BinaryField
open Gate Lean.Grind
variable {K : Type} [Field K] {r m : Nat} (F : BinaryField K r)

theorem inj {x y : K} (h : F.write x = F.write y) : x = y := by
  rw [← F.left x, ← F.left y, h]

theorem read_add (a b : Bits (Fin r)) :
    F.read (Gate.add a b) = F.read a + F.read b := by
  apply F.inj
  rw [F.map_add,F.right,F.right,F.right]

theorem read_zero : F.read Gate.zero = 0 := by rw [← F.map_zero, F.left]

theorem flag : ∃ w, F.write 1 w = true := by
  classical
  by_cases e : ∃ w, F.write 1 w = true
  · exact e
  · have h : F.write 0 = F.write 1 := by
      rw [F.map_zero]
      funext w
      cases hw : F.write 1 w with
      | false => rfl
      | true => exact False.elim (e ⟨w,hw⟩)
    exact False.elim (Field.zero_ne_one (F.inj h))

noncomputable def sampler : Bias.FieldData K where
  all := F.all
  nodup := F.nodup
  exhaustive := F.full
  chi x := F.write x (Classical.choose F.flag)
  additive x y := by rw [F.map_add]; rfl
  nonzero := ⟨1,Classical.choose_spec F.flag⟩

include F in
theorem inject (h : m ≤ 2^r) :
    ∃ f : Fin m → K, ∀ i j, f i = f j → i = j := by
  have ok (i : Fin m) : i.val < F.all.length := by rw [F.size]; omega
  exact ⟨fun i => F.all[i.val]'(ok i),fun _ _ e => Fin.ext (F.nodup.getElem_inj.mp e)⟩

include F in
/-- The distinguished point at zero stores the secret. -/
theorem points (room : m+1 ≤ 2^r) :
    ∃ f : Option (Fin m) → K, f none = 0 ∧ ∀ i j, f i = f j → i = j := by
  obtain ⟨g,hg⟩ := F.inject room
  let num : Option (Fin m) → Fin (m+1) := fun i => i.elim 0 Fin.succ
  refine ⟨fun i => g (num i) - g 0, by change g 0 - g 0 = 0; grind, ?_⟩
  intro i j h
  have he := hg (num i) (num j) (by grind)
  cases i <;> cases j <;> simp [num] at he ⊢ <;>
    first | exact he | exact Fin.succ_ne_zero _ he | exact Fin.succ_ne_zero _ he.symm

end DPF.BinaryField
