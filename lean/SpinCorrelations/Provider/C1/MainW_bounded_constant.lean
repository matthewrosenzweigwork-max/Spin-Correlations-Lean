module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_bounded_constant`. -/
theorem Provider.mainW_bounded_constant {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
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
              Real.exp (-Real.log n ^ 2) := by
  obtain ⟨n₁, hn₁, hlarge, hI⟩ := mainInput h0 h1 hγ hγ8
  exact ⟨n₁, fun n hn B U A Cn hB hU hL C hC =>
    hI.bounded_constant hγ (by linarith) hc hα0 hα1 ha hb hn (hlarge n hn).2 hB hU hL hC⟩

end SpinCorrelations

end
