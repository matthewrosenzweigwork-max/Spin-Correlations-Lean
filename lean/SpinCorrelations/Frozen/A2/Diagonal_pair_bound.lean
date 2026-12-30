module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Diagonal_pair_bound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- If all `W_I` are diagonal in the spin basis, two given levels are closer than `ε` with probability at
most `ε` (lines 167-173). -/
theorem diagonal_pair_bound {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian)
    (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} {σ τ : Config n} (hne : σ ≠ τ) {ε : ℝ} (hε : 0 < ε) :
    (disorderMeasure n).real
      {ω | ‖hamiltonian W γ ω σ σ - hamiltonian W γ ω τ τ‖ < ε} ≤ ε :=
  by exact SpinCorrelations.Provider.diagonal_pair_bound hW hdiag γ hne hε

end SpinCorrelations

end
