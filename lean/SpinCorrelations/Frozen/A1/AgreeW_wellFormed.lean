module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.AgreeW_wellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The matrices `W_ℓ(λ)` of the variant that agrees up to length `R` are real symmetric contractions preserving the
magnetization (lines 1746-1750). -/
theorem agreeW_wellFormed (R : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (agreeW R lam ℓ) ∧ ‖agreeW R lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (agreeW R lam ℓ) :=
  by exact SpinCorrelations.Provider.agreeW_wellFormed R h0 h1 ℓ

end SpinCorrelations

end
