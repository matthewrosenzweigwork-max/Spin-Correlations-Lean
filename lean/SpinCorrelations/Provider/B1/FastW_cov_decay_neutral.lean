module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.ChainRotation
public import SpinCorrelations.Lib.Matrix.CovHamiltonian
public import SpinCorrelations.Lib.Rot.DecayFamily
public import SpinCorrelations.Lib.Chain.WellFormed

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.fastW_cov_decay_neutral`. -/
theorem Provider.fastW_cov_decay_neutral {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (heven : Even n)
    (K : Interval n) {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n}
    (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ ω, IsNeutralEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by
  exact ⟨((aemeasurable_cov_hamiltonian (fun ℓ => by rw [fastW_eq]; exact ((fastFamily 0).toW_symmetry ℓ).1.isHermitian) γ A B).2 ψ hψ).1,
    (fastFamily 0).lintegral_maxAbsCov_le wordRotation (fun _ => mul_zero _) hγ hγ8 hST hA hB hA1 hB1 ψ
      fun ω i => by rw [← fastW_eq]; exact (hψ ω).unit i⟩

end SpinCorrelations

end
