module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.integrable_uncovered`. -/
theorem Provider.integrable_uncovered {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) (S : Finset (Fin n)) :
    Integrable (fun ω => (uncovered (coveredSites B ω) S : ℝ)) (disorderMeasure n) := by
  exact integrable_uncovered_of_measurableSet hB.measurableSet_event S _

end SpinCorrelations

end
