module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_small_gap_sector

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The two close levels can be taken in one magnetization sector, for every `n ≥ 129`, even or odd (lines 262-264):
with at least the probability in (1.4), two levels of one sector are closer than `e^{-an}`. -/
theorem mainW_small_gap_sector {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian (mainW lam) γ ω))
          (Real.exp (-(a * n)))} :=
  by exact SpinCorrelations.Provider.mainW_small_gap_sector h0 h1 hγ hγ8 ha hn

end SpinCorrelations

end
