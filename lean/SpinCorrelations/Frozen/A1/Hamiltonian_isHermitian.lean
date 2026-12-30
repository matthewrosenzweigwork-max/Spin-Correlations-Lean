module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A1.Hamiltonian_isHermitian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- `H_n` is self-adjoint for every realization of the disorder (lines 131-142). -/
theorem hamiltonian_isHermitian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) : (hamiltonian W γ ω).IsHermitian :=
  by exact SpinCorrelations.Provider.hamiltonian_isHermitian hW γ ω

end SpinCorrelations

end
