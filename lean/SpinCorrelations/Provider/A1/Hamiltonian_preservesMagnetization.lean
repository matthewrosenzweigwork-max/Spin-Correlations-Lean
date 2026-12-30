module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.hamiltonian_preservesMagnetization`. -/
theorem Provider.hamiltonian_preservesMagnetization {W : Interaction}
    (hW : ∀ ℓ, PreservesMagnetization (W ℓ)) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    PreservesMagnetization (hamiltonian W γ ω) := by
  exact hamiltonian_mem_magSubmodule hW γ ω

end SpinCorrelations

end

