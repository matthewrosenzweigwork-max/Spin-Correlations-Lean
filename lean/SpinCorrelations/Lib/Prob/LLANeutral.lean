module

public import SpinCorrelations.Lib.Prob.LLAFails
public import SpinCorrelations.Definitions

/-! # (1.2) fails in the neutral sector, and full limited level attraction fails -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- (1.2) fails for the smallest spacing in the neutral sector (lines 67-69, 253-262); only even `n ≥ 2` are used. -/
theorem not_lla_bound_neutral_aux (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < ε} ≤ C₀ ^ n * ε ^ ν := by
  rintro ⟨C₀, ν, hν, h⟩
  have hC : 0 < |C₀| + 1 := by positivity
  have hlog : 0 ≤ Real.log (|C₀| + 1) := Real.log_nonneg (by linarith [abs_nonneg C₀])
  have ha : 0 < (Real.log (|C₀| + 1) + 1) / ν := by positivity
  obtain ⟨n₀, hn₀⟩ := lla_neutral_fails_at_scale_aux (ν := ν) hC ha (by rw [div_mul_cancel₀ _ hν.ne']; linarith) hγ hγ8
  have he : Even (2 * (n₀ + 1)) := even_two_mul _
  have h1 := hn₀ (2 * (n₀ + 1)) (by omega) he lam
  refine absurd ((h (2 * (n₀ + 1)) (by omega) he _ (Real.exp_pos _)).trans ?_) (not_le.2 h1)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.exp_pos _).le _)
  calc C₀ ^ (2 * (n₀ + 1)) ≤ |C₀ ^ (2 * (n₀ + 1))| := le_abs_self _
    _ = |C₀| ^ (2 * (n₀ + 1)) := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _

/-- Full limited level attraction fails: already its first clause does (lines 146-155, 257-262). -/
theorem not_lla_aux (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) : ¬ LLA (mainW lam) γ := by
  rintro ⟨C₀, ν, hν, h, -⟩
  exact not_lla_bound_aux lam hγ hγ8 ⟨C₀, ν, hν, h⟩

end SpinCorrelations

end
