module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.AgreeW_eq_of_lt

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Beyond length `R`, the variant that agrees up to length `R` is the main family (lines 1746-1750). -/
theorem agreeW_eq_of_lt {R ℓ : ℕ} (h : R < ℓ) (lam : ℝ) : agreeW R lam ℓ = mainW lam ℓ :=
  by exact SpinCorrelations.Provider.agreeW_eq_of_lt h lam

end SpinCorrelations

end
