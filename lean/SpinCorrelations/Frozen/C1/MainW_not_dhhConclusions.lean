module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_not_dhhConclusions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- For fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which all conclusions of DHH Theorem 1,
`DHHConclusions`, hold for all `0 < γ < γ₀` (lines 390-394). This follows from `mainW_not_dhh`, which needs only
conclusions (i) and (ii). -/
theorem mainW_not_dhhConclusions {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → DHHConclusions (mainW lam) γ α c C :=
  by exact SpinCorrelations.Provider.mainW_not_dhhConclusions h0 h1

end SpinCorrelations

end
