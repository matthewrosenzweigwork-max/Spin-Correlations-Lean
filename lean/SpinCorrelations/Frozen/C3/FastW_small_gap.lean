module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_small_gap

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Spacing bound for the fast family (lines 1759-1764, 1779-1783, 1812-1821): for every `C > 4`, `a > 0` and
`γ ≤ 1/8` there is `n₀`, not depending on `λ`, such that for `n ≥ n₀`
`P(g_n < e^{-an}) ≥ exp[-exp(C (log log n)²)]`; also in the neutral sector for `n` even. -/
theorem fastW_small_gap {C a γ : ℝ} (hC : 4 < C) (ha : 0 < a) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (fastW lam) γ ω)) < Real.exp (-(a * n))}) :=
  by exact SpinCorrelations.Provider.fastW_small_gap hC ha hγ hγ8

end SpinCorrelations

end
