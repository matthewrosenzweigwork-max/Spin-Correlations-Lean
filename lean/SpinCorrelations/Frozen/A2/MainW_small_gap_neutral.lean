module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_small_gap_neutral

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The bound of `mainW_small_gap`, `P(g_n < e^{-an}) ≥ exp[-15(1 + a + |log γ|)(log n)²]`, with the minimum spacing
of the levels in the sector of zero magnetization, `n` even (lines 253-255). -/
theorem mainW_small_gap_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) (heven : Even n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))} :=
  by exact SpinCorrelations.Provider.mainW_small_gap_neutral h0 h1 hγ hγ8 ha hn heven

end SpinCorrelations

end
