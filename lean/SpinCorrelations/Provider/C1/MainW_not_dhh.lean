module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.mainW_not_dhh`. -/
theorem Provider.mainW_not_dhh {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ, 0 < γ → γ < γ₀ →
        ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
          IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
            ConjugationLocality γ c C B U := by
  exact mainW_not_dhh_aux h0 h1

end SpinCorrelations

end
