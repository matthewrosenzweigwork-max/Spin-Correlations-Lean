module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_no_uniform_locality`. -/
theorem Provider.mainW_no_uniform_locality {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : coverSeries γ α c < 1) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
        ConjugationLocality γ c C B U := by
  exact mainW_no_uniform_locality_aux h0 h1 hγ hγ8 hc hα0 hα1 hρ C

end SpinCorrelations

end
