module

public import SpinCorrelations.Lib.Rot.FastInput
public import SpinCorrelations.Lib.Prob.FastBridge

/-! Proposition 1.2 for the fast family: (4.14) from lines 1785-1810 discharges the premise of lines 1823-1834. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

theorem fastPert {lam γ q : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq1 : q < 1) : FastPert lam γ q := by
  obtain ⟨j₀, hj₀, h⟩ := fast_pert h0 hγ (by linarith) hq hq1 hq
  refine ⟨2 ^ j₀, fun r hr => ?_⟩
  have hr1 : 1 < r := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hr
  have h2 := h _ (Nat.le_log_of_pow_le one_lt_two hr) r (Nat.lt_pow_succ_log_self one_lt_two r) _ le_rfl
  have hk1 : 1 ≤ wordLen (Nat.log 2 r ^ 2) := by unfold wordLen; omega
  have h3 := fast_bridge_sizes h0 h1 hγ hγ8 hk1 hr1 (ξ := 1) (by norm_num) le_rfl
  generalize wordLen (Nat.log 2 r ^ 2) = k at *
  generalize 2 ^ (Nat.log 2 r ^ 2 - 1) = D at *
  have hk := pow_pos hγ k
  change γ ^ r * (fastWeight (k + r) * lam) ≤ fastWeight k / 16 ∧ 4 * fastWeight k * q ^ D ≤ q * (γ ^ r * (fastWeight (k + r) * lam))
  rw [pow_add] at h2 h3
  constructor
  · refine le_of_mul_le_mul_left ?_ hk
    linarith [h3.2.1.trans h3.2.2]
  · refine le_of_mul_le_mul_left ?_ hk
    linarith

theorem fastW_obstruction_aux {lam γ c α : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α < 1) {P : ℝ≥0∞} (hP : 0 < P) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization (fastW lam) γ U → TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 * ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
          K * Real.exp (5 / α * Real.log (Real.log n) ^ 2))) ≤ eLpNorm Cn P (disorderMeasure n) :=
  fastW_obstruction_of_pert (q := 1 / 512) h0 hγ hγ8 (by norm_num) le_rfl (fastPert h0 h1 hγ hγ8 (by norm_num) (by norm_num)) hc hα0 hα1 hP

end SpinCorrelations
