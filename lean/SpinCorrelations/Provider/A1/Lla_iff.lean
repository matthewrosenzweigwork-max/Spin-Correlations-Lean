module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Restriction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.lla_iff`. -/
theorem Provider.lla_iff (W : Interaction) (γ : ℝ) :
    LLA W γ ↔ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν := by
  exact lla_iff_aux W γ

end SpinCorrelations

end

