module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Prob_covered_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- (1.11), lines 381-386: the series converges and `P(x ∈ 𝓡_n) ≤ ρ` for every site. -/
theorem prob_covered_le {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)) ∧
      ∀ (n : ℕ) (B : Interval n → Set (Disorder n)), CoverCondition γ α c B → ∀ x : Fin n,
        (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤ coverSeries γ α c :=
  by exact SpinCorrelations.Provider.prob_covered_le hγ hγ1 hc hα

end SpinCorrelations

end
