module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.SmallSpacing_exponent

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- **Proposition 2.2**, lines 797-807, for `m ≥ 3` (line 792) and `D = 2^{m-1}`. The constants depend
only on `m` and the two laws: they are chosen before the probability space and the independent variables
`v`, `t` with these laws. The second part assumes in addition that `t` is bounded away from zero. -/
theorem smallSpacing_exponent {m : ℕ} (hm : 3 ≤ m) (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ)
    (hlaw : IsAdmissibleLaw μv μt) :
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
        P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ∧
          P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) ∧
    ((∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t) →
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
          P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | gap (opK (v ω) (t ω)) < ε} ∧
            P.real {ω | gap (opK (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) :=
  by exact SpinCorrelations.Provider.smallSpacing_exponent hm μv μt hlaw

end SpinCorrelations

end
