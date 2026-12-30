module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.AgreeW_eq_of_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For the variant that agrees up to length `R`, the interaction at lengths at most `R` does not depend on `λ`:
it is the interaction at `λ = 0` (lines 1746-1750). -/
theorem agreeW_eq_of_le {R ℓ : ℕ} (h : ℓ ≤ R) (lam : ℝ) : agreeW R lam ℓ = mainW 0 ℓ :=
  by exact SpinCorrelations.Provider.agreeW_eq_of_le h lam

end SpinCorrelations

end
