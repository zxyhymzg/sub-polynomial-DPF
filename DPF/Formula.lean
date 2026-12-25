import DPF.TermCount

/-! Size of a fan-in-two Boolean formula, charged by leaf occurrences.
A formula with n leaves has n-1 binary gates. The input predicate is
instantiated with individual private bits and fair-coin coordinates. -/
namespace DPF.Time
open Gate
variable {U V I J K : Type}

inductive Cost (B : (U → Bool) → Prop) : Nat → (U → Bool) → Prop
  | const (c : Bool) : Cost B 1 (fun _ => c)
  | read {f : U → Bool} (h : B f) : Cost B 1 f
  | xor {n m : Nat} {f g : U → Bool} : Cost B n f → Cost B m g →
      Cost B (n+m) (fun u => f u ^^ g u)
  | and {n m : Nat} {f g : U → Bool} : Cost B n f → Cost B m g →
      Cost B (n+m) (fun u => f u && g u)
  | more {n m : Nat} {f : U → Bool} : Cost B n f → n ≤ m → Cost B m f

abbrev Wire (I J K : Type) := I ⊕ J ⊕ J ⊕ K ⊕ K ⊕ K ⊕ K

def wire (r : Tape I J K) : Bits (Wire I J K) :=
  Sum.elim r.q (Sum.elim r.a (Sum.elim r.b (Sum.elim r.m00
    (Sum.elim r.m01 (Sum.elim r.m10 r.m11)))))

def inputs (b : List (U → Bool)) (g : U × Tape I J K → Bool) : Prop :=
  (∃ f ∈ b, g = fun t => f t.1) ∨ (∃ i, g = fun t => wire t.2 i)

end DPF.Time
