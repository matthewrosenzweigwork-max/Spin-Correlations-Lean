module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.FastW_wellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The matrices `W_ℓ(λ)` of the fast family are real symmetric contractions preserving the magnetization (lines
1770-1778). -/
theorem fastW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (fastW lam ℓ) :=
  by exact SpinCorrelations.Provider.fastW_wellFormed h0 h1 ℓ

end SpinCorrelations

end
