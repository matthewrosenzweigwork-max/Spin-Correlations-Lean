module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.FastW_cov_decay_neutral

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The bound of `fastW_cov_decay` in the sector of zero magnetization, `n` even (lines 238-242, 251-255, 1836-1838). -/
theorem fastW_cov_decay_neutral {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (heven : Even n)
    (K : Interval n) {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n}
    (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ ω, IsNeutralEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) :=
  by exact SpinCorrelations.Provider.fastW_cov_decay_neutral hγ hγ8 heven K hST hA hB hA1 hB1 ψ hψ

end SpinCorrelations

end
