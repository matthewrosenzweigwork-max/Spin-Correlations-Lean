module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Lib.Matrix.CorrelationBound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.agreeW_correlation`. -/
theorem Provider.agreeW_correlation (R : ℕ) {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1)
    (hR : R < 4 * Nat.log 2 r + 10 + r) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by
  rw [agreeW_eq]
  exact correlationBound_twentyseven (fun ℓ => if ℓ ≤ R then 0 else lam) (fun ℓ => ((agreeFamily R lam).toW_symmetry ℓ).1.isHermitian) hγ hγ8 hr hlam h1
    (ite_eq_right (by unfold wordLen; omega)) hy hfit _ _

end SpinCorrelations

end
