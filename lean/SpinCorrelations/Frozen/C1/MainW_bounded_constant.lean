module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_bounded_constant

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 1638-1642: if `C_n ≤ C` almost surely, then for `n ≥ n₀`, with `n₀` not depending on `C` or on the
data, `P(ℓ_n(Q_n) > 2 log(2C)/(c|log γ|)) ≤ e^{-(log n)²}`. Here `A` is any constant with
`c|log γ|A^α ≥ b + 3`, `b = 27(1+|log γ|)` (lines 1510-1512, 1596), and `Q_n` is formed with it. -/
theorem mainW_bounded_constant {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {a : ℝ} (ha : 0 < a) (hb : 27 * (1 + |Real.log γ|) + 3 ≤ c * |Real.log γ| * a ^ α) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ∀ C : ℝ, (∀ᵐ ω ∂disorderMeasure n, Cn ω ≤ ENNReal.ofReal C) →
          (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
            (uncovered (coveredSites B ω) (middleSites n ⌈a * Real.log n ^ (2 / α)⌉₊) : ℝ)} ≤
              Real.exp (-Real.log n ^ 2) :=
  by exact SpinCorrelations.Provider.mainW_bounded_constant h0 h1 hγ hγ8 hc hα0 hα1 ha hb

end SpinCorrelations

end
