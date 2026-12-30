module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.LLAFails

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.mainW_lla_fails_at_scale`. -/
theorem Provider.mainW_lla_fails_at_scale {C₀ ν a γ : ℝ} (hC : 0 < C₀) (ha0 : 0 < a)
    (ha : Real.log C₀ < a * ν) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))}) := by
  obtain ⟨n₀, h1⟩ := lla_fails_at_scale_aux hC ha0 ha hγ hγ8
  obtain ⟨n₁, h2⟩ := lla_neutral_fails_at_scale_aux hC ha0 ha hγ hγ8
  exact ⟨max n₀ n₁, fun n hn lam _ _ => ⟨h1 n ((le_max_left _ _).trans hn) lam, fun he => h2 n ((le_max_right _ _).trans hn) he lam⟩⟩

end SpinCorrelations

end

