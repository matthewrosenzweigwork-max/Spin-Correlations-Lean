module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.MeasurableGap
public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.measurable_gap_hamiltonian`. -/
theorem Provider.measurable_gap_hamiltonian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ) :
    Measurable fun ω : Disorder n => gap (hamiltonian W γ ω) := by
  exact measurable_gap (Measurable.of_eval_matrix _ fun σ τ => measurable_hamiltonian_apply W γ σ τ)
    fun ω => hamiltonian_isHermitian hW γ ω

end SpinCorrelations

end

