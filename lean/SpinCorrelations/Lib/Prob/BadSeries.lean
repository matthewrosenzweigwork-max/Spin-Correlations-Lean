module

public import SpinCorrelations.Lib.Prob.BadEvent
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The probability that a site is covered -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set

/-- Shift of the index `m ≥ 8`. -/
def geEightEquiv : ℕ ≃ {m : ℕ // 8 ≤ m} where
  toFun n := ⟨n + 8, by omega⟩
  invFun m := m - 8
  left_inv n := by simp
  right_inv m := Subtype.ext (by have := m.2; simp only; omega)

/-- `∑_{m ≥ 8} (4m+10) 2^{-4m-10} = 2^{-42} (42·16/15 + 64/225)`, an arithmetic-geometric series. -/
theorem hasSum_word_series :
    HasSum (fun m : {m : ℕ // 8 ≤ m} => (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10))
      ((2 : ℝ)⁻¹ ^ 42 * (42 * (16 / 15) + 64 / 225)) := by
  rw [← geEightEquiv.hasSum_iff]
  have hr : ‖((1 : ℝ) / 16)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num
  have h1 := (hasSum_geometric_of_norm_lt_one hr).mul_left 42
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 4
  have h3 := (h1.add h2).mul_left ((2 : ℝ)⁻¹ ^ 42)
  convert h3 using 1
  · funext n
    have e : (2 : ℝ) ^ (-(4 * ((n + 8 : ℕ) : ℝ)) - 10) = 2⁻¹ ^ 42 * (1 / 16) ^ n := by
      rw [show -(4 * ((n + 8 : ℕ) : ℝ)) - 10 = -((42 + 4 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_add, pow_mul, mul_inv, ← inv_pow, ← inv_pow]
      norm_num
    simp only [Function.comp, geEightEquiv, Equiv.coe_fn_mk]
    rw [e]; push_cast; ring
  · norm_num

/-- One term: `k γ^{k/3} ≤ k 2^{-k}` for `γ ≤ 1/8` (lines 956-957). -/
theorem word_term_le {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤ (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) := by
  have hk : (wordLen m : ℝ) = 4 * m + 10 := by simp [wordLen]
  have h8 : ((1 : ℝ) / 8) = 2 ^ (-3 : ℝ) := by
    rw [Real.rpow_neg zero_le_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h : γ ^ ((wordLen m : ℝ) / 3) ≤ (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) := by
    refine (Real.rpow_le_rpow hγ.le hγ8 (by positivity)).trans_eq ?_
    rw [h8, ← Real.rpow_mul zero_le_two, hk]; congr 1; ring
  rw [hk] at h ⊢
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem summable_word_terms {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hγ _).le)
    (fun m => word_term_le hγ hγ8 m) hasSum_word_series.summable

/-- `P(x ∈ 𝓡) ≤ ∑_{m ≥ 8} k_m γ^{k_m/3}`: at most `k_m` intervals of length `k_m` contain `x`, the others have no bad
event (lines 954-957). -/
theorem prob_covered_le_series {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (x : Fin n) :
    (disorderMeasure n).real {ω | x ∈ coveredSites (badEvent γ) ω} ≤
      ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := by
  classical
  set e : {m : ℕ // 8 ≤ m} → ℕ := fun m => wordLen m with he
  have hinj : Function.Injective e := fun m m' h => Subtype.ext (by
    simp only [he, wordLen] at h; omega)
  set f : ℕ → ℝ := (range e).indicator fun ℓ => γ ^ ((ℓ : ℝ) / 3) with hf
  have hf0 : ∀ ℓ, 0 ≤ f ℓ := fun ℓ => indicator_nonneg (fun _ _ => (Real.rpow_pos_of_pos hγ _).le) _
  have hfe : ∀ m, (e m : ℝ) * f (e m) = (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := fun m => by
    rw [hf, indicator_of_mem (mem_range_self m)]
  have hsupp : Function.support (fun ℓ : ℕ => (ℓ : ℝ) * f ℓ) ⊆ range e := by
    intro ℓ hℓ
    by_contra h
    exact hℓ (by simp only [hf, indicator_of_notMem h, mul_zero])
  have hs : Summable fun ℓ : ℕ => (ℓ : ℝ) * f ℓ := by
    rw [← hinj.summable_iff fun ℓ hℓ => Function.notMem_support.1 fun h => hℓ (hsupp h)]
    exact (summable_word_terms hγ hγ8).congr fun m => (hfe m).symm
  have ht : ∑' ℓ : ℕ, (ℓ : ℝ) * f ℓ = ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := by
    rw [← hinj.tsum_eq hsupp]; exact tsum_congr hfe
  have hb : ∀ I : Interval n, (disorderMeasure n).real (badEvent γ I) ≤ f I.len := by
    intro I
    by_cases h : ∃ m, 8 ≤ m ∧ I.len = wordLen m
    · obtain ⟨m, hm, h⟩ := h
      rw [hf, indicator_of_mem (show I.len ∈ range e from ⟨⟨m, hm⟩, h.symm⟩)]
      exact prob_badEvent_le_third hγ hγ8 I
    · push Not at h
      rw [badEvent_eq_empty γ I h, measureReal_empty]; exact hf0 _
  have hset : {ω : Disorder n | x ∈ coveredSites (badEvent γ) ω} =
      ⋃ I ∈ Finset.univ.filter (fun I : Interval n => x ∈ I.sites ∧ True), badEvent γ I := by
    ext ω
    simp only [coveredSites, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_iUnion,
      exists_prop, and_true]
    exact exists_congr fun I => and_comm
  rw [hset, ← ht]
  exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun I _ => hb I).trans
    (sum_intervals_mem_le_tsum x (fun _ => True) hf0 hs))

/-- Line 958, the numerical value: `2^{-42} (42·16/15 + 64/225) < 1.1·10⁻¹¹`. -/
theorem word_series_lt :
    ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) <
      1.1 * (10 : ℝ) ^ (-11 : ℤ) := by
  rw [hasSum_word_series.tsum_eq]; norm_num

/-- Lines 954-958: `P(x ∈ 𝓡) ≤ ∑ k_m γ^{k_m/3} ≤ ∑ (4m+10) 2^{-4m-10} < 1.1·10⁻¹¹`, with convergence. -/
theorem prob_mem_coveredSites_badEvent_aux {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      Summable (fun m : {m : ℕ // 8 ≤ m} => (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10)) ∧
      (∀ (n : ℕ) (x : Fin n), (disorderMeasure n).real {ω | x ∈ coveredSites (badEvent γ) ω} ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) <
        1.1 * (10 : ℝ) ^ (-11 : ℤ) :=
  ⟨summable_word_terms hγ hγ8, hasSum_word_series.summable, fun _ x => prob_covered_le_series hγ hγ8 x,
    (summable_word_terms hγ hγ8).tsum_le_tsum (fun m => word_term_le hγ hγ8 m) hasSum_word_series.summable,
    word_series_lt⟩

end SpinCorrelations

end
