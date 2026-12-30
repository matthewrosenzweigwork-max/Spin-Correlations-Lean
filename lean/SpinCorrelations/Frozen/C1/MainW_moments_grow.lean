module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_moments_grow

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 389-390: if `ρ < 1`, `ρ` as in (1.11), every fixed positive moment of `C_n` grows at least exponentially:
for every rate `κ < p c |log γ| (1-ρ)/2`, which may be positive, `E C_n^p ≥ e^{κn}` for all large `n`, uniformly in
the data. -/
theorem mainW_moments_grow {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : coverSeries γ α c < 1) {p κ : ℝ} (hp : 0 < p)
    (hκ : κ < p * c * |Real.log γ| * (1 - coverSeries γ α c) / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (κ * n)) ≤ ∫⁻ ω, Cn ω ^ p ∂disorderMeasure n :=
  by exact SpinCorrelations.Provider.mainW_moments_grow h0 h1 hγ hγ8 hc hα0 hα1 hρ hp hκ

end SpinCorrelations

end
