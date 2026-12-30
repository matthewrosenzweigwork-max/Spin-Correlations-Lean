module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Lib.Matrix.CorrelationBound

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_correlation_small_lam`. -/
theorem Provider.mainW_correlation_small_lam {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ}
    (hr : 256 ≤ r) (h0 : 0 < lam) (hlam : lam < (2 : ℝ) ^ (14 - 3 * (r : ℤ))) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal ((lam * (2 : ℝ) ^ (3 * (r : ℤ) - 14)) ^
            (2 * (Nat.log 2 r : ℝ) / (2 ^ (Nat.log 2 r - 1) - 1)) *
              Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by
  rw [mainW_eq]
  exact correlationBound_small (fun _ => lam) (fun ℓ => ((mainFamily lam).toW_symmetry ℓ).1.isHermitian) hγ hγ8 hr h0 hlam rfl hy hfit _ _

end SpinCorrelations

end
