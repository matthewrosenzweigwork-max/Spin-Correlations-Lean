module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FastSpacing
public import SpinCorrelations.Lib.Chain.NoStretched
public import SpinCorrelations.Lib.Chain.Restriction

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_no_stretched_spacing`. -/
theorem Provider.fastW_no_stretched_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (∀ a : ℝ, 0 < a → ¬ ∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ≤
        C' * Real.exp (-(c' * (n : ℝ) ^ α))) ∧
    (¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν) ∧
    ¬ LLA (fastW lam) γ := by
  have h : ∀ a : ℝ, 0 < a → ¬ ∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ≤
        C' * Real.exp (-(c' * (n : ℝ) ^ α)) := by
    intro a ha
    obtain ⟨n₀, hn⟩ := fastW_small_gap_aux (C := 5) (by norm_num) ha hγ hγ8
    exact not_stretched_of_lower (by norm_num) fun n h => (hn n h lam).1
  have h' := not_lla_bound_of_not_stretched
    (P := fun n ε => (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < ε}) h
  exact ⟨h, h', fun hc => h' ((lla_iff_aux _ γ).1 hc)⟩

end SpinCorrelations

end

