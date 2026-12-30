module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.LLAFails

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_not_lla_bound`. -/
theorem Provider.mainW_not_lla_bound {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by
  exact not_lla_bound_aux lam hγ hγ8

end SpinCorrelations

end

