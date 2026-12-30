module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_obstruction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proposition 1.2 for the fast family (lines 1823-1834): the hypotheses are those of
`mainW_obstruction` with the other Hamiltonian, the leading term is the same, and the error is
`O(exp((5/α)(log log n)²))`. -/
theorem fastW_obstruction {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (fastW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
            ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
              K * Real.exp (5 / α * Real.log (Real.log n) ^ 2))) ≤
          eLpNorm Cn p (disorderMeasure n) :=
  by exact SpinCorrelations.Provider.fastW_obstruction h0 h1 hγ hγ8 hc hα0 hα1 hp

end SpinCorrelations

end
