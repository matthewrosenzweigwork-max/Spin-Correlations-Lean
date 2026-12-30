module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_not_lla_bound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- **Limited level attraction fails** for every `λ ∈ [0,1]` and `0 < γ ≤ 1/8`: there are no `C₀` and
`ν > 0` for which the displayed bound (1.2) holds for all `n ≥ 1` and `ε > 0` (lines 257-262). -/
theorem mainW_not_lla_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν :=
  by exact SpinCorrelations.Provider.mainW_not_lla_bound h0 h1 hγ hγ8

end SpinCorrelations

end
