module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.MeasurableGap
public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.measurableSet_hasCloseLevels`. -/
theorem Provider.measurableSet_hasCloseLevels {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ)
    (δ : ℝ) :
    MeasurableSet
      {ω : Disorder n | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian W γ ω)) δ} := by
  have h : {ω : Disorder n | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian W γ ω)) δ} =
      ⋃ M : ℤ, {ω : Disorder n | HasCloseLevels (sectorPart M (hamiltonian W γ ω)) δ} := by
    ext ω; simp
  rw [h]
  refine MeasurableSet.iUnion fun M => ?_
  have h1 : Measurable fun ω : Disorder n => sectorPart M (hamiltonian W γ ω) :=
    Measurable.of_eval_matrix _ fun σ τ => measurable_hamiltonian_apply W γ σ.1 τ.1
  have h2 : ∀ ω : Disorder n, (sectorPart M (hamiltonian W γ ω)).IsHermitian :=
    fun ω => (hamiltonian_isHermitian hW γ ω).submatrix _
  exact measurableSet_closeLevels h1 h2 δ

end SpinCorrelations

end

