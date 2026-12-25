import DPF.BinaryField
import DPF.RSPoints
import DPF.Parameters

/-! Numerical and field inputs shared by the two outer codes. -/
namespace DPF
open Size

/-- The sampler's dyadic field sizes are all available in the binary tower. -/
theorem Parameters.fields : Parameters.Fields := by
  intro i
  obtain ⟨K, f, ⟨F⟩⟩ := BinaryField.exists_field i
  exact ⟨K, f, F.sampler, F.size⟩

/-- Per-party bit budget at public scale S and gap exponent C. -/
def Main.limit (S C : Nat) := 2^(2^((14+11*(3*C+4))*(V S*V S)))

end DPF
