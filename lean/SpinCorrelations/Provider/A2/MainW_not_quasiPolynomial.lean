module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.LLAFails

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_not_quasiPolynomial`. -/
theorem Provider.mainW_not_quasiPolynomial {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) : ¬ QuasiPolynomialSpacingBound (mainW lam) γ := by
  exact not_quasiPolynomial_aux lam hγ hγ8

end SpinCorrelations

end

