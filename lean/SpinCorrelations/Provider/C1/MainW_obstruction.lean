module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_obstruction`. -/
theorem Provider.mainW_obstruction {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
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
          eLpNorm Cn p (disorderMeasure n) := by
  obtain ⟨n₁, hn₁, hlarge, hI⟩ := mainInput h0 h1 hγ hγ8
  exact hI.exists_constant_log (rareConst_pos γ).le hn₁ hlarge hγ (by linarith) hc hα0 hα1 norm_opJAt hp

end SpinCorrelations

end
