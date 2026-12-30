module

public import SpinCorrelations.Lib.Prob.FieldEvent
public import SpinCorrelations.Lib.Prob.LLAFails
public import SpinCorrelations.Lib.Prob.WordEvent

/-! # Two printed chains of Section 2 in full: lines 695-700 and 773-782

No other file needs these theorems. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Filter

/-- Lines 695-700, the display with all its members. Take a word at `a`, `T = γ^{k_m}`, `t = γ^{k_m} ξ_I`, and a realization of the disorder in the event
(2.17), `|v_j| ≤ qT/(4m)` for all `j`, with `t ≥ T/4`. Then `max_{1≤j≤D} |s^j·v| ≤ ∑_i |v_i| ≤ qT/4 ≤ qt`, where `D = 2^{m-1}`. -/
theorem max_signDot_chain {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {m a : ℕ} (hf : a + wordLen m ≤ n) {q : ℝ} (hq : 0 ≤ q) {ω : Disorder n}
    (hv : ∀ j, |effField γ ω m a hf j| ≤ q * γ ^ wordLen m / (4 * m)) (ht : γ ^ wordLen m / 4 ≤ γ ^ wordLen m * wordAmplitude ω m a hf) :
    (Finset.Icc 1 (2 ^ (m - 1))).sup' (Finset.nonempty_Icc.2 Nat.one_le_two_pow) (fun j => |signDot (signSeq m j) (effField γ ω m a hf)|) ≤
        ∑ i, |effField γ ω m a hf i| ∧
      ∑ i, |effField γ ω m a hf i| ≤ q * γ ^ wordLen m / 4 ∧
      q * γ ^ wordLen m / 4 ≤ q * (γ ^ wordLen m * wordAmplitude ω m a hf) := by
  have hT : 0 ≤ γ ^ wordLen m := pow_nonneg hγ _
  refine ⟨Finset.sup'_le _ _ fun j _ => abs_signDot_le_sum _ _, ?_, by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ht hq⟩
  refine (Finset.sum_le_sum fun i _ => hv i).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; positivity
  · have : (m : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq; field_simp

/-- Lines 773-782, the display with the values inserted, `0 < γ ≤ 1/8`.
First part, `s = n²` in (2.24): for all large `n`, uniformly in `λ`, `4⌈log₂ n²⌉ + 10 ≤ n` and `e^{-60(1+|log γ|)(log n)²} = e^{-15(1+|log γ|)(log n²)²} ≤ ℙ(g_n < e^{-n²})`.
Second part, `ε̃ = e^{-n}` in the proposed bound: if it holds with constants `ν`, `c₄` for all `n` and all `0 < ε̃ ≤ v₀`, then for all large `n`
`ℙ(g_n < e^{-n²}) = ℙ(g_n < ε̃^n) ≤ ε̃^{ν(1+c₄(log n)²)} = e^{-νn(1+c₄(log n)²)}`.
Third part: for `ν > 0`, `c₄ ≥ 0` the last number is smaller than the first one for all large `n`, so the two estimates exclude each other. -/
theorem finer_spacing_square_chain {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 * ⌈Real.logb 2 ((n : ℝ) ^ 2)⌉₊ + 10 ≤ n ∧
      Real.exp (-(60 * (1 + |Real.log γ|) * Real.log n ^ 2)) = Real.exp (-(15 * (1 + |Real.log γ|) * Real.log ((n : ℝ) ^ 2) ^ 2)) ∧
      ∀ lam : ℝ, Real.exp (-(15 * (1 + |Real.log γ|) * Real.log ((n : ℝ) ^ 2) ^ 2)) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(n : ℝ) ^ 2)}) ∧
    (∀ lam ν c₄ v₀ : ℝ, 0 < v₀ →
      (∀ n : ℕ, 1 ≤ n → ∀ v : ℝ, 0 < v → v ≤ v₀ →
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < v ^ n} ≤ v ^ (ν * (1 + c₄ * Real.log n ^ 2))) →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Real.exp (-(n : ℝ)) ≤ v₀ ∧ Real.exp (-(n : ℝ)) ^ n = Real.exp (-(n : ℝ) ^ 2) ∧
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(n : ℝ) ^ 2)} ≤
          Real.exp (-(n : ℝ)) ^ (ν * (1 + c₄ * Real.log n ^ 2)) ∧
        Real.exp (-(n : ℝ)) ^ (ν * (1 + c₄ * Real.log n ^ 2)) = Real.exp (-(ν * n * (1 + c₄ * Real.log n ^ 2)))) ∧
    ∀ ν c₄ : ℝ, 0 < ν → 0 ≤ c₄ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Real.exp (-(ν * n * (1 + c₄ * Real.log n ^ 2))) < Real.exp (-(60 * (1 + |Real.log γ|) * Real.log n ^ 2)) := by
  have hpow : ∀ n : ℕ, Real.exp (-(n : ℝ)) ^ n = Real.exp (-(n : ℝ) ^ 2) := fun n => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  refine ⟨?_, fun lam ν c₄ v₀ hv0 h => ?_, fun ν c₄ hν hc => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_word_fits_sq.and (eventually_ge_atTop 129))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h2, h4⟩ := hN n hn
    have hn' : (129 : ℝ) ≤ n := by exact_mod_cast h4
    refine ⟨by unfold wordLen at h2; omega, ?_, fun lam => ?_⟩
    · rw [Real.log_pow]; congr 1; push_cast; ring
    · have key := (mainW_spacing_aux lam hγ hγ8 le_rfl (s := (n : ℝ) ^ 2) (by nlinarith) (n := n) (by nlinarith) rfl h2 fun _ => true).1
      simpa only [add_zero, zero_add, one_mul] using key
  · obtain ⟨N, hN⟩ := eventually_atTop.1
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hv0)).and (eventually_ge_atTop 1))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h3, h4⟩ := hN n hn
    have h3' : Real.exp (-(n : ℝ)) ≤ v₀ := le_of_lt h3
    refine ⟨h3', hpow n, ?_, ?_⟩
    · have := h n h4 _ (Real.exp_pos _) h3'
      rwa [hpow] at this
    · rw [← Real.exp_mul]; congr 1; ring
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_log_sq_lt (60 * (1 + |Real.log γ|)) hν)
    refine ⟨N, fun n hn => Real.exp_lt_exp.2 (neg_lt_neg ((hN n hn).trans_le ?_))⟩
    have : 0 ≤ ν * n * (c₄ * Real.log n ^ 2) := by positivity
    linarith

end SpinCorrelations

end
