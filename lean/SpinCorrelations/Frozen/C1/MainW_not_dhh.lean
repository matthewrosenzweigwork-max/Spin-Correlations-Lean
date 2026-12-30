module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_not_dhh

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 390-394: for fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which conclusions
(i) and (ii) of DHH Theorem 1 hold for all `n ≥ 1` and all `0 < γ < γ₀`. The clause of (ii) on measurable
choices is not used, which makes the statement stronger. -/
theorem mainW_not_dhh {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ, 0 < γ → γ < γ₀ →
        ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
          IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
            ConjugationLocality γ c C B U :=
  by exact SpinCorrelations.Provider.mainW_not_dhh h0 h1

end SpinCorrelations

end
