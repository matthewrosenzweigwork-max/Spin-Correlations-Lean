module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Hamiltonian_preservesMagnetization

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `H_n` preserves the magnetization if the interaction does (lines 226, 253-255). -/
theorem hamiltonian_preservesMagnetization {W : Interaction}
    (hW : ∀ ℓ, PreservesMagnetization (W ℓ)) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    PreservesMagnetization (hamiltonian W γ ω) :=
  by exact SpinCorrelations.Provider.hamiltonian_preservesMagnetization hW γ ω

end SpinCorrelations

end
