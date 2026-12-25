import DPF.Gate
import DPF.Bias

namespace DPF
open Gate Lean.Grind

/-- A binary field with an explicit additive coordinate system. -/
structure BinaryField (K : Type) [Field K] (r : Nat) where
  all : List K
  nodup : all.Nodup
  full : ∀ x, x ∈ all
  size : all.length = 2^r
  write : K → Bits (Fin r)
  read : Bits (Fin r) → K
  left : ∀ x, read (write x) = x
  right : ∀ w, write (read w) = w
  map_zero : write 0 = Gate.zero
  map_add : ∀ x y, write (x + y) = Gate.add (write x) (write y)

end DPF
