module

public import SpinCorrelations.Lib.Rot.Families3
public import SpinCorrelations.Lib.Chain.WellFormed
public import SpinCorrelations.Frozen.A1.Hamiltonian_isHermitian
public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_cov_decay`. -/
theorem Provider.mainW_cov_decay {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (K : Interval n)
    {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (mainW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by
  exact (mainFamily 0).cov_decay (fun _ => rfl) hγ hγ8 (fun ω => hamiltonian_isHermitian (fun ℓ => ((mainFamily 0).toW_symmetry ℓ).1.isHermitian) γ ω) hST hA hB hA1 hB1 ψ (by simpa only [mainW_eq] using hψ)

end SpinCorrelations

end
