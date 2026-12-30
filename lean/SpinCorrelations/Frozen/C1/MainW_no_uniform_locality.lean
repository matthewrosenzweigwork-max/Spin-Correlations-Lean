module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.MainW_no_uniform_locality

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- What the proof gives at one fixed `γ` with `ρ < 1`, `ρ` as in (1.11): for every constant `C`, (1.8) and
conclusion (ii) of DHH Theorem 1 with constant `C` are impossible for all large `n` (lines 389-394). -/
theorem mainW_no_uniform_locality {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : coverSeries γ α c < 1) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
        ConjugationLocality γ c C B U :=
  by exact SpinCorrelations.Provider.mainW_no_uniform_locality h0 h1 hγ hγ8 hc hα0 hα1 hρ C

end SpinCorrelations

end
