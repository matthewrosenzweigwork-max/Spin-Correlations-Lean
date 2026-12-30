module

public import SpinCorrelations.Lib.Matrix.CovMeasurable
public import SpinCorrelations.Lib.Prob.SimpleSpectrum
public import SpinCorrelations.Lib.Prob.DiagonalChain
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian

/-! Averages and maxima of `|Cov_ψ(X,Y)|` over eigenbases of `H_n` are a.e. measurable functions of the disorder. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

/-- Not in the paper: for every interaction with Hermitian matrices, fixed observables `X`, `Y` and every choice of orthonormal eigenbases of `H_n`, or of its
neutral part, the average (and the maximum) of `|Cov_ψ(X,Y)|` over the basis is an a.e. measurable function of the disorder. For the neutral part the
hypothesis that a neutral eigenbasis is chosen for every realization is all that is used of the magnetization. -/
theorem aemeasurable_cov_hamiltonian {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) {n : ℕ} (X Y : Op n) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian W γ ω) (ψ ω)) →
      AEMeasurable (fun ω => maxAbsCov (ψ ω) X Y) (disorderMeasure n) ∧ AEMeasurable (fun ω => avgAbsCov (ψ ω) X Y) (disorderMeasure n)) ∧
    ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ, (∀ ω, IsNeutralEigenbasis (hamiltonian W γ ω) (ψ ω)) →
      AEMeasurable (fun ω => maxAbsCov (ψ ω) X Y) (disorderMeasure n) ∧ AEMeasurable (fun ω => avgAbsCov (ψ ω) X Y) (disorderMeasure n) := by
  have hm : Measurable fun ω : Disorder n => hamiltonian W γ ω := Measurable.of_eval_matrix _ fun σ τ => measurable_hamiltonian_apply W γ σ τ
  have hH : ∀ ω : Disorder n, (hamiltonian W γ ω).IsHermitian := fun ω => hamiltonian_isHermitian hW γ ω
  have hs := ae_hasSimpleSpectrum_aux W γ n
  exact ⟨fun ψ hψ => aemeasurable_cov_eigenbasis hm hH hs hψ X Y, fun ψ hψ => aemeasurable_cov_neutralEigenbasis hm hH hs hψ X Y⟩

end SpinCorrelations

end
