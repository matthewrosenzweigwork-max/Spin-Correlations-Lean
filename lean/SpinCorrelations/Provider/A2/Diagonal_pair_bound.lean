module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.DiagonalChain

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.diagonal_pair_bound`. -/
theorem Provider.diagonal_pair_bound {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian)
    (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} {σ τ : Config n} (hne : σ ≠ τ) {ε : ℝ} (hε : 0 < ε) :
    (disorderMeasure n).real
      {ω | ‖hamiltonian W γ ω σ σ - hamiltonian W γ ω τ τ‖ < ε} ≤ ε := by
  exact ENNReal.toReal_le_of_le_ofReal hε.le (prob_close_energies_le W γ hne hε.le)

end SpinCorrelations

end

