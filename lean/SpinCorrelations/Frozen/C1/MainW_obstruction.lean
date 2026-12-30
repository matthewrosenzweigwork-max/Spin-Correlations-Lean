module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_obstruction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- **Proposition 1.2**, lines 361-377. For fixed `0 < λ ≤ 1`, `0 < γ ≤ 1/8`, `c > 0`,
`0 < α < 1` and `0 < p ≤ ∞` there is `K`, depending on nothing else, such that for every `n ≥ 2` and all data
satisfying (1.8) and (1.9)
`‖C_n‖_{L^p} ≥ exp[(c|log γ|/2) E ℓ_n([1,n]) - K (log n)^{2/α}]` in `[0,∞]`. By
`ofReal_exp_le_iff_le_log` this is (1.10), `log ‖C_n‖_{L^p} ≥ …`, with `log ∞ = ∞`. Neither `C_n`
nor the `A_{x,I}` are assumed measurable; for a `C_n` that is not a.e. measurable Mathlib's norm is `∞`, and the
bound is trivial. -/
theorem mainW_obstruction {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
            ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
              K * Real.log n ^ (2 / α))) ≤
          eLpNorm Cn p (disorderMeasure n) :=
  by exact SpinCorrelations.Provider.mainW_obstruction h0 h1 hγ hγ8 hc hα0 hα1 hp

end SpinCorrelations

end
