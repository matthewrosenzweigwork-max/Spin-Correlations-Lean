module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mean_uncovered_ge`. -/
theorem Provider.mean_uncovered_ge {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α)
    (hρ : coverSeries γ α c < 1) {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) :
    (1 - coverSeries γ α c) * n ≤
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n := by
  exact mean_uncovered_univ_ge hγ hγ1 hc hα hB

end SpinCorrelations

end
