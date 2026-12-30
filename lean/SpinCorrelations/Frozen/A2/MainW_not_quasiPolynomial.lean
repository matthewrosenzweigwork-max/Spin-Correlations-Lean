module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_not_quasiPolynomial

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The weakened estimate (I.42) of Borgnia et al., `QuasiPolynomialSpacingBound`, which is uniform in the
resolution `v`, also fails (lines 773-782). Nothing is claimed about a single fixed `v`. -/
theorem mainW_not_quasiPolynomial {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) : ¬ QuasiPolynomialSpacingBound (mainW lam) γ :=
  by exact SpinCorrelations.Provider.mainW_not_quasiPolynomial h0 h1 hγ hγ8

end SpinCorrelations

end
