module

public import SpinCorrelations.Lib.Rot.Families3
public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian
public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_interleaved_upper`. -/
theorem Provider.fastW_interleaved_upper {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) := by
  exact (fastFamily 0).interleaved_upper (fun _ => mul_zero _) hγ hγ8 (fun ω => hamiltonian_isHermitian (fun ℓ => ((fastFamily 0).toW_symmetry ℓ).1.isHermitian) γ ω) hST hA hB hA1 hB1 ψ (by simpa only [fastW_eq] using hψ)

end SpinCorrelations

end
