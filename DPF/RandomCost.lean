import DPF.Schedule

/-!
# Generation cost for an additive sharing map

Every additive Boolean function of the tape is the parity of a subset
of its coordinates. The proof works with an enumeration that may contain
duplicates, so no extra condition on the tape is needed.
-/
namespace DPF.Time
open Gate

/-- If the form vanishes whenever the listed coordinates vanish, it costs
at most one read per listed bit and a terminal zero. -/
private theorem parity_cost {U R : Type} {B : (U × Bits R → Bool) → Prop}
    (read : ∀ r, B (fun t => t.2 r)) (rs : List R) (f : Bits R → Bool)
    (hf : Linear.Additive f)
    (ker : ∀ v, (∀ r ∈ rs, v r = false) → f v = false) :
    Cost B (rs.length+1) (fun t => f t.2) := by
  classical
  induction rs generalizing f with
  | nil =>
    have eq : f = fun _ => false := funext fun v => ker v (by simp)
    rw [eq]
    exact .const false
  | cons r rs ih =>
    let e := fun s => decide (s = r)
    let g := fun v : Bits R => f v ^^ (v r && f e)
    have linear : Linear.Additive g := by
      intro x y
      simp only [g, hf x y, add]
      cases f x <;> cases f y <;> cases x r <;> cases y r <;> cases f e <;> rfl
    have vanish (v : Bits R) (hv : ∀ s ∈ rs, v s = false) : g v = false := by
      cases hr : v r with
      | false => simp [g, hr, ker v (by simp [hr]; exact hv)]
      | true =>
        have h : f (add v e) = false := by
          apply ker
          intro s hs
          by_cases eq : s = r
          · simp [add, e, eq, hr]
          · have mem := (List.mem_cons.mp hs).resolve_left eq
            simp [add, e, eq, hv s mem]
        simpa only [g, hr, Bool.true_and, hf v e] using h
    have rest := ih g linear vanish
    rw [List.length_cons]
    cases he : f e with
    | false =>
      simp only [g, he, Bool.and_false, Bool.xor_false] at rest
      exact rest.more (Nat.le_succ _)
    | true =>
      have full := rest.xor (Cost.read (read r))
      simpa only [g, he, Bool.and_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using full

/-- One share bit is one base-coordinate read plus a parity of tape bits. -/
theorem share_cost {U R I A : Type} (rs : List R) (hr : ∀ i, i ∈ rs)
    (enc : Masks U R I A) (i : I) (a : A) :
    Cost ((Coins.raw rs hr).source (fun _ : U → Bool => True)) (rs.length+2)
      (fun t => enc.enc t.1 t.2 i a) := by
  let B := (Coins.raw rs hr).source (fun _ : U → Bool => True)
  have read (r : R) : B (fun t => t.2 r) := .inr ⟨r, rfl⟩
  have base : Cost B 1 (fun t => enc.base t.1 i a) :=
    .read (.inl ⟨fun u => enc.base u i a, trivial, rfl⟩)
  have noise := parity_cost read rs (enc.noise (i,a)) (enc.linear (i,a)) (by
    intro v hv
    have eq : add v v = v := by
      funext r
      simp [add, hv r (hr r)]
    have h := enc.linear (i,a) v v
    rwa [eq, Bool.xor_self] at h)
  exact (base.xor noise).more (by omega)

end DPF.Time
