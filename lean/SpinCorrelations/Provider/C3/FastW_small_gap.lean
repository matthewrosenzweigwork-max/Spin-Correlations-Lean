module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FastSpacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_small_gap`. -/
theorem Provider.fastW_small_gap {C a γ : ℝ} (hC : 4 < C) (ha : 0 < a) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (fastW lam) γ ω)) < Real.exp (-(a * n))}) := by
  obtain ⟨n₀, h⟩ := fastW_small_gap_aux hC ha hγ hγ8
  exact ⟨n₀, fun n hn lam _ _ => h n hn lam⟩

end SpinCorrelations

end

