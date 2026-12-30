module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Measurable_gap_neutralPart

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The gap in the neutral sector is a measurable function of the disorder (lines 144-148, 253-255). -/
theorem measurable_gap_neutralPart {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => gap (neutralPart (hamiltonian W γ ω)) :=
  by exact SpinCorrelations.Provider.measurable_gap_neutralPart hW γ n

end SpinCorrelations

end
