module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Lib.Prob.ResonantFraction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Proof of `SpinCorrelations.mainW_resonant_fraction`. -/
theorem Provider.mainW_resonant_fraction {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    ∃ E : Set (Disorder n), MeasurableSet E ∧
      (2 : ℝ)⁻¹ ^ 6 * fieldWindow γ (Nat.log 2 r) ^ (2 * Nat.log 2 r) ≤ (disorderMeasure n).real E ∧
      (disorderMeasure n).real E ≤
        (2 : ℝ)⁻¹ ^ 6 * (2 * fieldWindow γ (Nat.log 2 r)) ^ (2 * Nat.log 2 r) ∧
      ∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
          ∀ᵐ ω ∂disorderMeasure n, ω ∈ E →
            ((2 : ℝ) ^ 21 * (r : ℝ) ^ 8)⁻¹ * 2 ^ n ≤
              (Nat.card {i : Config n // 1 / 2 ≤ ‖cov (ψ ω i)
                (opJAt n y (by have := eight_le_log hr; omega))
                (opJAt n (y + r) (by have := eight_le_log hr; omega))‖} : ℝ) := by
  exact resonant_fraction_aux hγ hγ8 hr hlam h1 hy hfit _ _

end SpinCorrelations

end

