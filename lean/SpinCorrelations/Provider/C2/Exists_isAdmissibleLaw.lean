module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.AdmissibleLaw

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.exists_isAdmissibleLaw`. -/
theorem Provider.exists_isAdmissibleLaw (m : ℕ) :
    ∃ (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ), IsProbabilityMeasure μv ∧ IsProbabilityMeasure μt ∧
      IsAdmissibleLaw μv μt ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t := by
  exact exists_isAdmissibleLaw_aux m

end SpinCorrelations

end

