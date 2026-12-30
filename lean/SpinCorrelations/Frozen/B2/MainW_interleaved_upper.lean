module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_interleaved_upper

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- (3.26), lines 1164-1177: at `λ = 0`, for contractions `A`, `B` with disjoint supports
`S`, `T` in any position, `E max_ψ |Cov_ψ(A,B)| ≤ ∑_{(x,y) ∈ 𝒫} γ^{(y-x)/6}`, for every choice of
eigenbasis; the maximum is a.e. measurable. -/
theorem mainW_interleaved_upper {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) :=
  by exact SpinCorrelations.Provider.mainW_interleaved_upper hγ hγ8 hn hST hA hB hA1 hB1 ψ hψ

end SpinCorrelations

end
