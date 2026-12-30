module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.DiagonalChain

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.measurable_hamiltonian`. -/
theorem Provider.measurable_hamiltonian (W : Interaction) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => hamiltonian W γ ω := by
  exact measurable_pi_iff.2 fun σ => measurable_pi_iff.2 fun τ => measurable_hamiltonian_apply W γ σ τ

end SpinCorrelations

end

