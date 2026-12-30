module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_small_gap

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Theorem 1.1 (1), (1.4) with `C = 15`, for the defined family (lines 230-235, 251): for `0 ≤ λ ≤ 1`,
`0 < γ ≤ 1/8`, `a > 0` and `n ≥ 129`, the minimum spacing satisfies
`P(g_n < e^{-an}) ≥ exp[-15(1 + a + |log γ|)(log n)²]`. -/
theorem mainW_small_gap {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} :=
  by exact SpinCorrelations.Provider.mainW_small_gap h0 h1 hγ hγ8 ha hn

end SpinCorrelations

end
