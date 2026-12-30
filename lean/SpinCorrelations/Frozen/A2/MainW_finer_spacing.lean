module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_finer_spacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- (2.24), lines 758-765: `P(g_n < e^{-s}) ≥ exp[-15(1 + |log γ|)(log s)²]` for real `s ≥ n ≥ 129` with
`4⌈log₂ s⌉ + 10 ≤ n`, in the full spectrum and, for `n` even, in the sector of zero magnetization. -/
theorem mainW_finer_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 129 ≤ n) {s : ℝ} (hs : (n : ℝ) ≤ s)
    (hfit : 4 * ⌈Real.logb 2 s⌉₊ + 10 ≤ n) :
    Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-s)} ∧
      (Even n →
        Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-s)}) :=
  by exact SpinCorrelations.Provider.mainW_finer_spacing h0 h1 hγ hγ8 hn hs hfit

end SpinCorrelations

end
