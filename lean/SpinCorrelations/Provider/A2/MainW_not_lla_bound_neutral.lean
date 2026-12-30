module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.LLANeutral

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.mainW_not_lla_bound_neutral`. -/
theorem Provider.mainW_not_lla_bound_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < ε} ≤
        C₀ ^ n * ε ^ ν := by
  exact not_lla_bound_neutral_aux lam hγ hγ8

end SpinCorrelations

end

