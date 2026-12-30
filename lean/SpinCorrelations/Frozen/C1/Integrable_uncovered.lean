module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Integrable_uncovered

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- `ℓ_n(S)` is integrable under the cover condition, so its expectation is a genuine one (lines 353-357,
374). -/
theorem integrable_uncovered {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) (S : Finset (Fin n)) :
    Integrable (fun ω => (uncovered (coveredSites B ω) S : ℝ)) (disorderMeasure n) :=
  by exact SpinCorrelations.Provider.integrable_uncovered hB S

end SpinCorrelations

end
