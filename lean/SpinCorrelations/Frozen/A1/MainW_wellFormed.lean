module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.MainW_wellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The matrices `W_ℓ(λ)` are real symmetric contractions preserving the magnetization (lines 225-226,
617-628). -/
theorem mainW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (mainW lam ℓ) ∧ ‖mainW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (mainW lam ℓ) :=
  by exact SpinCorrelations.Provider.mainW_wellFormed h0 h1 ℓ

end SpinCorrelations

end
