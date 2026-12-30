module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.C3.One_le_log_sq
public import SpinCorrelations.Lib.Prob.FastCorrelation

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_exceeds_stretched`. -/
theorem Provider.fastW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n := by
  intro C' c' α hC' hc' hα
  obtain ⟨r₁, h2, h⟩ := fastW_correlationBound (C := 5) (by norm_num) h0 h1 hγ hγ8
  obtain ⟨r₂, h3⟩ := stretched_lt_double_exp 5 hC' hc' hα
  refine ⟨max r₁ r₂, h2.trans (le_max_left _ _), fun r hr n y hy hfit ψ hψ => ?_⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (h3 r ((le_max_right _ _).trans hr))).trans_le
    ((h r ((le_max_left _ _).trans hr) n y hy hfit _ _).1 ψ hψ).2

end SpinCorrelations

end

