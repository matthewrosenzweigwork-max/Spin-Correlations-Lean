module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.Exists_isAdmissibleLaw

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The hypotheses can be met, with `t` bounded away from zero. -/
theorem exists_isAdmissibleLaw (m : ℕ) :
    ∃ (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ), IsProbabilityMeasure μv ∧ IsProbabilityMeasure μt ∧
      IsAdmissibleLaw μv μt ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t :=
  by exact SpinCorrelations.Provider.exists_isAdmissibleLaw m

end SpinCorrelations

end
