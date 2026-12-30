module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Mean_uncovered_ge

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- If `ρ < 1`, `ρ` as in (1.11), then `E ℓ_n([1,n]) ≥ (1-ρ) n` (lines 388-389). -/
theorem mean_uncovered_ge {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α)
    (hρ : coverSeries γ α c < 1) {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) :
    (1 - coverSeries γ α c) * n ≤
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.mean_uncovered_ge hγ hγ1 hc hα hρ hB

end SpinCorrelations

end
