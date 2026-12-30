module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.C3.One_le_log_sq
public import SpinCorrelations.Lib.Prob.FastCorrelation

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_correlation`. -/
theorem Provider.fastW_correlation {C lam γ : ℝ} (hC : 4 < C) (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
      (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
      (∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) ∧
      (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
        (∀ ω, IsNeutralEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) := by
  obtain ⟨r₀, h1, h⟩ := fastW_correlationBound hC h0 h1 hγ hγ8
  exact ⟨r₀, h1, fun r hr n y hy hfit => h r hr n y hy hfit _ _⟩

end SpinCorrelations

end

