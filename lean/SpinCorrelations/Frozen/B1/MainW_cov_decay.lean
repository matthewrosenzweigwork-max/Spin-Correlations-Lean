module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.MainW_cov_decay

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Assertion (2), (1.5), with `C = 1` and `c = 1/6` (lines 238-242, 251-252): at `λ = 0`, for
contractions `A`, `B` supported on opposite sides of an interval `K` of `d = |K| ≥ 1` sites,
`E max_ψ |Cov_ψ(A,B)| ≤ γ^{d/6}`, for every choice of eigenbasis; the maximum is a.e. measurable. -/
theorem mainW_cov_decay {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (K : Interval n)
    {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) :=
  by exact SpinCorrelations.Provider.mainW_cov_decay hγ hγ8 K hST hA hB hA1 hB1 ψ hψ

end SpinCorrelations

end
