module

public import SpinCorrelations.Lib.Prob.FastBridge
public import SpinCorrelations.Lib.Prob.SmallSpacing

/-! # Printed intermediate claims in full: lines 1803-1807 and 814-818 -/

@[expose] public section

namespace SpinCorrelations

open Filter Topology

/-- Line 1803: `log(k+r) = j log 2 + O(1)` with the constant `log 3`: for `j ≥ 12`, `k = 4j² + 10`, `2^j ≤ r < 2^{j+1}` one has `2^j ≤ k + r ≤ 3·2^j`. -/
theorem fast_log_length {j r : ℕ} (hj : 12 ≤ j) (hr : 2 ^ j ≤ r) (hr' : r < 2 ^ (j + 1)) :
    0 ≤ Real.log (wordLen (j ^ 2) + r : ℕ) - j * Real.log 2 ∧ Real.log (wordLen (j ^ 2) + r : ℕ) - j * Real.log 2 ≤ Real.log 3 := by
  have h1 := (three_wordLen_sq_le_two_pow hj).2
  have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' _ _
  have h2 : 2 ^ j ≤ wordLen (j ^ 2) + r := by omega
  have h3 : wordLen (j ^ 2) + r ≤ 3 * 2 ^ j := by omega
  have h4 : 0 < wordLen (j ^ 2) + r := lt_of_lt_of_le (by positivity) h2
  constructor
  · rw [sub_nonneg, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  · rw [sub_le_iff_le_add, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast h4) (by exact_mod_cast h3)

/-- Lines 1803-1807, in full, with explicit absolute constants, for `j ≥ 12`, `k = 4j² + 10`, `2^j ≤ r < 2^{j+1}`, `D = 2^{j²-1}`:
`log(k+r) = j log 2 + O(1)`, the error in `[0, log 3]`; `log D = (j² - 1) log 2`; and `exp((log(k+r))²)/D = exp(-j² log 2 (1 - log 2) + O(j))`, the error in `[0, 4j]`. Since
`log 2 < 1`, this tends to zero as `j → ∞`, for every choice of `r = r(j)`. -/
theorem fast_weight_asymptotics :
    (∀ j r : ℕ, 12 ≤ j → 2 ^ j ≤ r → r < 2 ^ (j + 1) →
      (0 ≤ Real.log (wordLen (j ^ 2) + r : ℕ) - j * Real.log 2 ∧ Real.log (wordLen (j ^ 2) + r : ℕ) - j * Real.log 2 ≤ Real.log 3) ∧
      Real.log ((2 : ℝ) ^ (j ^ 2 - 1)) = ((j : ℝ) ^ 2 - 1) * Real.log 2 ∧
      ∃ E : ℝ, 0 ≤ E ∧ E ≤ 4 * j ∧
        Real.log (wordLen (j ^ 2) + r : ℕ) ^ 2 - Real.log ((2 : ℝ) ^ (j ^ 2 - 1)) = -((j : ℝ) ^ 2 * Real.log 2 * (1 - Real.log 2)) + E ∧
        Real.exp (Real.log (wordLen (j ^ 2) + r : ℕ) ^ 2) / 2 ^ (j ^ 2 - 1) =
          Real.exp (-((j : ℝ) ^ 2 * Real.log 2 * (1 - Real.log 2)) + E)) ∧
    Real.log 2 < 1 ∧
    ∀ r : ℕ → ℕ, (∀ᶠ j in atTop, 2 ^ j ≤ r j ∧ r j < 2 ^ (j + 1)) →
      Tendsto (fun j : ℕ => Real.exp (Real.log (wordLen (j ^ 2) + r j : ℕ) ^ 2) / 2 ^ (j ^ 2 - 1)) atTop (𝓝 0) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine ⟨fun j r hj hr hr' => ?_, by linarith, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := fast_log_length hj hr hr'
    have hD : Real.log ((2 : ℝ) ^ (j ^ 2 - 1)) = ((j : ℝ) ^ 2 - 1) * Real.log 2 := by
      rw [Real.log_pow, Nat.cast_sub (by nlinarith)]; push_cast; ring
    have h3 : Real.log 3 ≤ 1.2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h5 : Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
      have h6 := Real.exp_one_gt_d9
      have h7 := Real.add_one_le_exp (0.2 : ℝ)
      rw [h5]; nlinarith
    have hj' : (12 : ℝ) ≤ j := by exact_mod_cast hj
    set δ := Real.log (wordLen (j ^ 2) + r : ℕ) - j * Real.log 2 with hδ
    have hL : Real.log (wordLen (j ^ 2) + r : ℕ) = j * Real.log 2 + δ := by rw [hδ]; ring
    set ℓ := Real.log 2 with hℓ
    have hδ' : δ ≤ 1.2 := h2.trans h3
    have b1 : ℓ * δ ≤ 0.7 * 1.2 := mul_le_mul (by linarith) hδ' h1 (by norm_num)
    have b2 : (j : ℝ) * (ℓ * δ) ≤ j * (0.7 * 1.2) := mul_le_mul_of_nonneg_left b1 (by linarith)
    have b3 : δ ^ 2 ≤ 1.2 ^ 2 := pow_le_pow_left₀ h1 hδ' 2
    have b4 : 0 ≤ (j : ℝ) * (ℓ * δ) := mul_nonneg (by linarith) (mul_nonneg (by linarith) h1)
    have hE : Real.log (wordLen (j ^ 2) + r : ℕ) ^ 2 - Real.log ((2 : ℝ) ^ (j ^ 2 - 1)) =
        -((j : ℝ) ^ 2 * ℓ * (1 - ℓ)) + (2 * (j * (ℓ * δ)) + δ ^ 2 + ℓ) := by rw [hD, hL]; ring
    refine ⟨⟨h1, h2⟩, hD, 2 * (j * (ℓ * δ)) + δ ^ 2 + ℓ, by have := sq_nonneg δ; linarith, by norm_num at b2 b3; linarith, hE, ?_⟩
    rw [← hE, Real.exp_sub, Real.exp_log (by positivity)]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j₀, h1⟩ := fast_weight_div_dim (show 0 < ε / 2 by positivity)
    obtain ⟨j₁, h2⟩ := eventually_atTop.1 hr
    refine ⟨max j₀ j₁, fun j hj => ?_⟩
    have h3 := h1 j ((le_max_left _ _).trans hj) (r j) (h2 j ((le_max_right _ _).trans hj)).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith

/-- Lines 814-818, the whole chain. Let `m ≥ 3`, `D = 2^{m-1}`, `t ≥ t₀ > 0`, `0 < ε < 2^{-D}`, `0 < c ≤ min(1, t₀)/(2m)` (so `c` is small, depending on `m` and `t₀`
only) and `‖v‖_∞ < c ε^{1/D}`. With `q = m c ε^{1/D}/t`, which lies in `(0, 1/4)`:
`gap(K) ≤ 2 s_min(M) ≤ 2t q^D ≤ 2 (mc)^D t₀^{1-D} ε < ε`. -/
theorem spacing_chain {m : ℕ} (hm : 3 ≤ m) {t₀ t ε c : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hε : 0 < ε) (hε1 : ε < (1 / 2) ^ 2 ^ (m - 1))
    (hc : 0 < c) (hc' : c ≤ min 1 t₀ / (2 * m)) {v : Fin m → ℝ} (hv : ‖v‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))) :
    (0 < m * c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t ∧ m * c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t < 1 / 4) ∧
    gap (opK v t) ≤ 2 * sMin (matM v t) ∧
      2 * sMin (matM v t) ≤ 2 * t * (m * c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t) ^ 2 ^ (m - 1) ∧
      2 * t * (m * c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t) ^ 2 ^ (m - 1) ≤ 2 * (m * c) ^ 2 ^ (m - 1) * t₀ ^ (1 - (2 : ℤ) ^ (m - 1)) * ε ∧
      2 * (m * c) ^ 2 ^ (m - 1) * t₀ ^ (1 - (2 : ℤ) ^ (m - 1)) * ε < ε := by
  have ht' : 0 < t := ht₀.trans_le ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx0 : 0 < ε ^ ((1 : ℝ) / 2 ^ (m - 1)) := Real.rpow_pos_of_pos hε _
  have hmin : 0 < min 1 t₀ := lt_min one_pos ht₀
  have hmc0 : 0 < m * c := mul_pos hm' hc
  have hmc : m * c ≤ min 1 t₀ / 2 := by
    calc m * c ≤ m * (min 1 t₀ / (2 * m)) := mul_le_mul_of_nonneg_left hc' hm'.le
      _ = _ := by field_simp
  have hx1 : ε ^ ((1 : ℝ) / 2 ^ (m - 1)) < 1 / 2 := by
    have h1 := Real.rpow_lt_rpow hε.le hε1 (show (0 : ℝ) < 1 / 2 ^ (m - 1) by positivity)
    rwa [← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by norm_num), Nat.cast_pow, Nat.cast_two,
      mul_one_div_cancel (by positivity), Real.rpow_one] at h1
  have hx : (ε ^ ((1 : ℝ) / 2 ^ (m - 1))) ^ 2 ^ (m - 1) = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_pow, Nat.cast_two, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hd : ∀ j, |signDot (signSeq m j) v| ≤ m * c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) / t * t := fun j => by
    rw [div_mul_cancel₀ _ ht'.ne', mul_assoc]
    exact (abs_signDot_le_norm _ v).trans (mul_le_mul_of_nonneg_left hv.le hm'.le)
  obtain ⟨d, hd'⟩ : ∃ d, 2 ^ (m - 1) = d + 2 :=
    ⟨2 ^ (m - 1) - 2, by have := Nat.pow_le_pow_right two_pos (show 1 ≤ m - 1 by omega); omega⟩
  have hz : t₀ ^ (1 - (2 : ℤ) ^ (m - 1)) = (t₀ ^ (d + 1))⁻¹ := by
    have : (1 - (2 : ℤ) ^ (m - 1)) = -((d + 1 : ℕ) : ℤ) := by
      have h2 : ((2 : ℤ) ^ (m - 1)) = ((d + 2 : ℕ) : ℤ) := by rw [← hd']; push_cast; rfl
      rw [h2]; push_cast; ring
    rw [this, _root_.zpow_neg, zpow_natCast]
  refine ⟨⟨by positivity, ?_⟩, gap_opK_le (by omega) v t, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ ht']
    have h2 : m * c ≤ t / 2 := by have := min_le_right 1 t₀; linarith
    nlinarith
  · have := sMin_le_mul_pow v ht' fun j _ _ => hd j
    linarith
  · rw [hz, div_pow, mul_pow, hx, hd']
    have h1 : (t ^ (d + 1))⁻¹ ≤ (t₀ ^ (d + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ht₀.le ht _)
    have e : 2 * t * ((m * c) ^ (d + 2) * ε / t ^ (d + 2)) = 2 * (m * c) ^ (d + 2) * (t ^ (d + 1))⁻¹ * ε := by
      rw [pow_succ t (d + 1)]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hε.le
  · rw [hz, hd']
    have h1 : (min 1 t₀) ^ (d + 2) ≤ t₀ ^ (d + 1) := by
      rw [pow_succ]
      calc (min 1 t₀) ^ (d + 1) * min 1 t₀ ≤ t₀ ^ (d + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ hmin.le (min_le_right _ _) _) (min_le_left _ _) hmin.le (by positivity)
        _ = _ := mul_one _
    have h2 : (m * c) ^ (d + 2) ≤ t₀ ^ (d + 1) / 4 := by
      refine (pow_le_pow_left₀ hmc0.le hmc _).trans ?_
      rw [div_pow]
      refine div_le_div₀ (by positivity) h1 (by norm_num) ?_
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (m * c) ^ (d + 2) * (t₀ ^ (d + 1))⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    nlinarith

end SpinCorrelations

end
