module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_not_lla_bound_neutral

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The displayed bound (1.2) also fails for the minimum spacing in the sector of zero magnetization
(lines 67-69, 253-262): no `C₀` and `ν > 0` serve all even `n ≥ 2` and all `ε > 0`. The case `n = 0` is excluded
because `gap` is there the junk value `0`. Proved from `mainW_lla_fails_at_scale`. -/
theorem mainW_not_lla_bound_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < ε} ≤
        C₀ ^ n * ε ^ ν :=
  by exact SpinCorrelations.Provider.mainW_not_lla_bound_neutral h0 h1 hγ hγ8

end SpinCorrelations

end
