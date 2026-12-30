module

public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.prob_covered_le`. -/
theorem Provider.prob_covered_le {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)) ∧
      ∀ (n : ℕ) (B : Interval n → Set (Disorder n)), CoverCondition γ α c B → ∀ x : Fin n,
        (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤ coverSeries γ α c := by
  exact ⟨summable_coverSeries hγ hγ1 hc hα, fun _ _ hB x => prob_mem_coveredSites_le hγ hγ1 hc hα hB x⟩

end SpinCorrelations

end
