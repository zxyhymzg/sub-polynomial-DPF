import DPF.RSPoints
import DPF.UniPoly
import DPF.Grid
import DPF.Divisor

/-!
# A Reed–Solomon instance of the evaluation-space interface

At level n the space consists of evaluations of univariate polynomials of
degree at most nℓ. The random tape gives ℓ coefficients, with constant
term fixed at zero. For decoding we use Dℓ + 1 unrestricted coefficients.
-/
namespace DPF.RS
open Gate Lean.Grind AG

variable {K : Type} [Field K] {m r n : Nat}
    (F : BinaryField K r) (z : Option (Fin m) → K)

def coeff (u : Bits (Fin n × Fin r)) (i : Fin n) : K :=
  F.read (fun w => u (i,w))

theorem coeff_add (u v : Bits (Fin n × Fin r)) :
    coeff F (add u v) = fun i => coeff F u i + coeff F v i :=
  funext fun _ => F.read_add _ _

theorem coeff_surj (c : Fin n → K) : ∃ u, coeff F u = c :=
  ⟨fun j => F.write (c j.1) j.2, funext fun i => F.left (c i)⟩

def layer (n : Nat) (f : Option (Fin m) → Bits (Fin r)) :=
  ∃ p : K → K, Low n p ∧ ∀ i, F.write (p (z i)) = f i

def noise (u : Bits (Fin n × Fin r)) (i : Option (Fin m)) :=
  F.write (z i * eval (coeff F u) (z i))

def vector (u : Bits (Fin n × Fin r)) (i : Option (Fin m)) :=
  F.write (eval (coeff F u) (z i))

theorem affine (f : Option (Fin m) → Bits (Fin r)) (h : layer F z n f)
    (a b : K) : layer F z n (fun i => F.write (a * F.read (f i) + b)) := by
  obtain ⟨p,hp,eq⟩ := h
  refine ⟨_,hp.affine a b,?_⟩
  intro i
  simp only [← eq, F.left]

theorem param (u : Bits (Fin n × Fin r)) (a : Bits (Fin r)) :
    layer F z n (fun i => add a (noise F z u i)) := by
  refine ⟨fun x => F.read a + x * eval (coeff F u) x, ?_, ?_⟩
  · refine ⟨Fin.cases (F.read a) (coeff F u), ?_⟩
    intro x
    rw [eval]
    rfl
  · intro i
    rw [F.map_add, F.right]; rfl

theorem spans (hz : z none = 0) (f : Option (Fin m) → Bits (Fin r))
    (h : layer F z n f) (hf : f none = zero) :
    ∃ u : Bits (Fin n × Fin r), noise F z u = f := by
  obtain ⟨p,⟨c,hc⟩,eq⟩ := h
  have h₀ : p 0 = 0 := F.inj (by rw [F.map_zero, ← hz, eq, hf])
  have hconst : c 0 = 0 := by
    have e := hc 0
    rw [eval,h₀] at e
    grind
  obtain ⟨u,hu⟩ := coeff_surj F (fun i : Fin n => c i.succ)
  refine ⟨u,funext fun i => ?_⟩
  rw [noise, hu, ← eq i, ← hc, eval, hconst]
  congr 1
  grind

theorem represent {k : Nat} (h : n ≤ k) (f : Option (Fin m) → Bits (Fin r))
    (hf : layer F z n f) :
    ∃ u : Bits (Fin (k+1) × Fin r), vector F z u = f := by
  obtain ⟨p,hp,eq⟩ := hf
  obtain ⟨c,hc⟩ := hp.mono h
  obtain ⟨u,hu⟩ := coeff_surj F c
  refine ⟨u,funext fun i => ?_⟩
  rw [vector, hu, hc, eq]

theorem distance (hz : z none = 0) (inj : ∀ i j, z i = z j → i = j)
    (f : Option (Fin m) → Bits (Fin r)) (hf : layer F z n f)
    (zeroes : ∀ i, f (some i) = zero) (nz : f none ≠ zero) : m ≤ n := by
  obtain ⟨p,hp,eq⟩ := hf
  let l := (List.finRange m).map (fun i => z (some i))
  have nd : l.Nodup := by
    refine Divisor.nodup_map _ ?_ _ (List.nodup_finRange m)
    intro i j e
    exact Option.some.inj (inj _ _ e)
  have vanish : ∀ x ∈ l, p x = 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact F.inj (by rw [eq,zeroes,F.map_zero])
  have hne : p 0 ≠ 0 := fun h => nz (by rw [← eq, hz, h, F.map_zero])
  simpa [l] using hp.roots l nd vanish hne

/-- Polynomial evaluation at distinct points. The genus parameter is zero. -/
noncomputable def code (hz : z none = 0) (inj : ∀ i j, z i = z j → i = j)
    (ℓ D : Nat) : Basis (Fin m) (Fin r) (Fin ℓ × Fin r) (Fin (D*ℓ+1) × Fin r) m ℓ D 0 where
  ids := List.finRange m
  idsAll := List.mem_finRange
  num := List.length_finRange
  bits := List.finRange r
  bitsAll := List.mem_finRange
  one := F.write 1
  flag := Classical.choose F.flag
  norm := Classical.choose_spec F.flag
  mul u v := F.write (F.read u * F.read v)
  leftOne u := by rw [F.left, show 1 * F.read u = F.read u by grind, F.right]
  leftZero u := by rw [F.read_zero, show 0 * F.read u = 0 by grind,F.map_zero]
  rightZero u := by rw [F.read_zero, show F.read u * 0 = 0 by grind,F.map_zero]
  mem n := layer F z (n*ℓ)
  const := ⟨_,Low.const _ 1,fun _ => rfl⟩
  product := by
    intro n f g hf hg
    obtain ⟨p,hp,ep⟩ := hf
    obtain ⟨q,hq,eq⟩ := hg
    refine ⟨_,(hp.mul hq).mono (by rw [Nat.one_mul,Nat.succ_mul,Nat.add_comm]; exact Nat.le_refl _),?_⟩
    intro i
    simp only [← ep, ← eq, F.left]
  small := noise F z
  lin := by
    intro i w u v
    simp only [noise,coeff_add,eval_add]
    rw [show z i * (eval (coeff F u) (z i) + eval (coeff F v) (z i)) =
      z i * eval (coeff F u) (z i) + z i * eval (coeff F v) (z i) by grind, F.map_add]
    rfl
  vanishes u := by
    rw [noise,hz, show 0 * eval (coeff F u) 0 = 0 by grind, F.map_zero]
  param u a := by rw [Nat.one_mul]; exact param F z u a
  spans f hf h₀ := by rw [Nat.one_mul] at hf; exact spans F z hz f hf h₀
  large := vector F z
  linLarge := by
    intro i w u v
    simp only [vector, coeff_add, eval_add, F.map_add]
    rfl
  bounded v := ⟨_,⟨coeff F v,fun _ => rfl⟩,fun _ => rfl⟩
  ambient h hf := represent F z (Nat.mul_le_mul_right ℓ h) _ hf
  distance := distance F z hz inj

end DPF.RS
