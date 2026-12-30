module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_not_lla

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Limited level attraction in full, `LLA`, with its clause on subintervals, fails for every `λ ∈ [0,1]` and
`0 < γ ≤ 1/8` (lines 146-155, 257-262). -/
theorem mainW_not_lla {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) : ¬ LLA (mainW lam) γ :=
  by exact SpinCorrelations.Provider.mainW_not_lla h0 h1 hγ hγ8

end SpinCorrelations

end
