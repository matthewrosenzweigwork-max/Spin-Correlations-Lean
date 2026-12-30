module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.MainW_dhhConclusions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- At `λ = 0` the conclusions of DHH Theorem 1, `DHHConclusions`, hold with `c = 1/6` and a numerical `C`, chosen
before `γ`, `α` and `n` (lines 236-238). Proved from `mainW_quasilocal_diagonalization`. -/
theorem mainW_dhhConclusions :
    ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ α : ℝ, 0 < α → α < 1 →
      DHHConclusions (mainW 0) γ α (1 / 6) C :=
  by exact SpinCorrelations.Provider.mainW_dhhConclusions

end SpinCorrelations

end
