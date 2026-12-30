module

public import SpinCorrelations.Lib.Prob.FastNumerics

/-! # The coupling of the fast family still dominates the two splittings (lines 1788-1810): the inequalities between numbers -/

@[expose] public section

namespace SpinCorrelations

/-- `w` is nonincreasing on `ℓ ≥ 1`. -/
theorem fastWeight_anti {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) : fastWeight l ≤ fastWeight k := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ l := by exact_mod_cast hkl
  unfold fastWeight
  exact Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log (by linarith) h2) 2)))

/-- Lines 1789-1795: for `ξ_F ∈ [1/2, 1]` (from (4.6)), `T = γ^k w_k` and `u = λ γ^{k+r} w_{k+r} ξ_F`:
`½ λ γ^{k+r} w_{k+r} ≤ u ≤ γ^r T ≤ T/16`. -/
theorem fast_bridge_sizes {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    {ξ : ℝ} (hξ : 1 / 2 ≤ ξ) (hξ1 : ξ ≤ 1) :
    1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r) ≤ lam * γ ^ (k + r) * fastWeight (k + r) * ξ ∧
      lam * γ ^ (k + r) * fastWeight (k + r) * ξ ≤ γ ^ r * (γ ^ k * fastWeight k) ∧
      γ ^ r * (γ ^ k * fastWeight k) ≤ γ ^ k * fastWeight k / 16 := by
  have hw := fastWeight_pos (k + r)
  have hg := pow_pos hγ (k + r)
  have hT := mul_pos (pow_pos hγ k) (fastWeight_pos k)
  have hp : 0 < lam * γ ^ (k + r) * fastWeight (k + r) := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · refine (mul_le_of_le_one_right hp.le hξ1).trans ?_
    calc lam * γ ^ (k + r) * fastWeight (k + r) ≤ 1 * γ ^ (k + r) * fastWeight k :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hg.le) (fastWeight_anti hk (by omega)) hw.le (by positivity)
      _ = _ := by rw [pow_add]; ring
  · have h2 : γ ^ r ≤ 1 / 16 :=
      (pow_le_pow_of_le_one hγ.le (by linarith) hr).trans ((pow_le_pow_left₀ hγ.le hγ8 2).trans (by norm_num))
    nlinarith

/-- Lines 1796-1802: `log(T/u) ≤ log(2/λ) + r |log γ| + exp((log(k+r))²)` for every `u ≥ ½ λ γ^{k+r} w_{k+r}`, in particular for every
realization in the event, by lines 1785-1810. -/
theorem fast_log_ratio {lam γ : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k r : ℕ) {u : ℝ}
    (hu : 1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r) ≤ u) :
    Real.log (γ ^ k * fastWeight k / u) ≤ Real.log (2 / lam) + r * |Real.log γ| + Real.exp (Real.log (k + r : ℕ) ^ 2) := by
  have hw := fastWeight_pos (k + r)
  have hwk := fastWeight_pos k
  have hg := pow_pos hγ (k + r)
  have hgk := pow_pos hγ k
  have hp : 0 < 1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r) := by positivity
  refine (Real.log_le_log (div_pos (mul_pos hgk hwk) (hp.trans_le hu)) (div_le_div_of_nonneg_left (mul_pos hgk hwk).le hp hu)).trans ?_
  have e : γ ^ k * fastWeight k / (1 / 2 * lam * γ ^ (k + r) * fastWeight (k + r)) = 2 / lam * ((γ ^ r)⁻¹ * (fastWeight k / fastWeight (k + r))) := by
    rw [pow_add]; field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_div hwk.ne' hw.ne', abs_of_nonpos (Real.log_nonpos hγ.le hγ1)]
  have e1 : ∀ l : ℕ, Real.log (fastWeight l) = -Real.exp (Real.log l ^ 2) := fun l => Real.log_exp _
  rw [e1, e1]
  linarith [Real.exp_pos (Real.log k ^ 2)]

/-- Lines 1803-1807: with `k = 4j² + 10` and `D = 2^{j²-1}`, `exp((log(k+r))²)/D → 0` as `j → ∞`, uniformly in `r < 2^{j+1}`: here
`log(k+r) ≤ (j+2) log 2`, and `log 2 < 1`. -/
theorem fast_weight_div_dim {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, r < 2 ^ (j + 1) →
      Real.exp (Real.log (wordLen (j ^ 2) + r : ℕ) ^ 2) / 2 ^ (j ^ 2 - 1) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|Real.log ε|)
  refine ⟨max 60 N, fun j hj r hr => ?_⟩
  have h60 : 60 ≤ j := (le_max_left _ _).trans hj
  have hjN : |Real.log ε| ≤ j := hN.trans (by exact_mod_cast (le_max_right _ _).trans hj)
  have hj' : (60 : ℝ) ≤ j := by exact_mod_cast h60
  have h1 := (three_wordLen_sq_le_two_pow (show 12 ≤ j by omega)).2
  have h2 : wordLen (j ^ 2) + r ≤ 2 ^ (j + 2) := by
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' _ _
    have e2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := pow_succ' _ _
    omega
  have h3 : 1 ≤ wordLen (j ^ 2) + r := by unfold wordLen; omega
  have h4 : Real.log (wordLen (j ^ 2) + r : ℕ) ≤ (j + 2) * Real.log 2 := by
    calc _ ≤ Real.log ((2 : ℝ) ^ (j + 2)) := Real.log_le_log (by exact_mod_cast h3) (by exact_mod_cast h2)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have h5 : 0 ≤ Real.log (wordLen (j ^ 2) + r : ℕ) := Real.log_nonneg (by exact_mod_cast h3)
  have h6 := pow_le_pow_left₀ h5 h4 2
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ (j ^ 2 - 1) = Real.exp (((j : ℝ) ^ 2 - 1) * Real.log 2) := by
    have : ((j : ℝ) ^ 2 - 1) = ((j ^ 2 - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [this, Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [e, ← Real.exp_sub, ← Real.le_log_iff_exp_le hε]
  have h7 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
  set ℓ := Real.log 2 with hℓ
  have a1 : ℓ * (1 - ℓ) ≥ 1 / 5 := by nlinarith
  have a2 : ℓ ^ 2 ≤ 1 / 2 := by nlinarith
  have a3 : 1 / 5 * (j : ℝ) ^ 2 ≤ ℓ * (1 - ℓ) * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right a1 (by positivity)
  have a4 : ℓ ^ 2 * (4 * j + 4) ≤ 1 / 2 * (4 * j + 4) := mul_le_mul_of_nonneg_right a2 (by positivity)
  nlinarith

/-- Lines 1808-1810, first part: `log(T/u) = o(D)` as `j → ∞`, uniformly in `r < 2^{j+1}` and in all `u ≥ ½ λ γ^{k+r} w_{k+r}`. -/
theorem fast_log_ratio_little_o {lam γ : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, 12 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, r < 2 ^ (j + 1) → ∀ u : ℝ,
      1 / 2 * lam * γ ^ (wordLen (j ^ 2) + r) * fastWeight (wordLen (j ^ 2) + r) ≤ u →
        Real.log (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) / u) ≤ ε * 2 ^ (j ^ 2 - 1) := by
  obtain ⟨j₁, h1⟩ := fast_weight_div_dim (show 0 < ε / 2 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge ((|Real.log (2 / lam)| + |Real.log γ|) / (ε / 2))
  refine ⟨max 12 (max j₁ N), le_max_left _ _, fun j hj r hr u hu => (fast_log_ratio h0 hγ hγ1 _ r hu).trans ?_⟩
  have h12 : 12 ≤ j := (le_max_left _ _).trans hj
  have hj1 : j₁ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hjN : (|Real.log (2 / lam)| + |Real.log γ|) / (ε / 2) ≤ j := hN.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hj)
  have h2 := h1 j hj1 r hr
  rw [div_le_iff₀ (by positivity)] at h2
  rw [div_le_iff₀ (by positivity)] at hjN
  have h3 : (j : ℝ) * 2 ^ (j + 1) ≤ 2 ^ (j ^ 2 - 1) := by
    calc (j : ℝ) * 2 ^ (j + 1) ≤ 2 ^ j * 2 ^ (j + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.lt_two_pow_self.le
      _ = 2 ^ (j + (j + 1)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by have : 12 * j ≤ j ^ 2 := by nlinarith
                                                omega)
  have h4 : (r : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast hr.le
  have h5 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
  have h6 : Real.log (2 / lam) + r * |Real.log γ| ≤ (|Real.log (2 / lam)| + |Real.log γ|) * 2 ^ (j + 1) := by
    have b1 : Real.log (2 / lam) ≤ |Real.log (2 / lam)| * 2 ^ (j + 1) := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h5)
    have b2 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (Real.log γ))
    linarith
  have h7 : (|Real.log (2 / lam)| + |Real.log γ|) * 2 ^ (j + 1) ≤ ε / 2 * 2 ^ (j ^ 2 - 1) := by
    calc _ ≤ (j : ℝ) * (ε / 2) * 2 ^ (j + 1) := mul_le_mul_of_nonneg_right hjN (by positivity)
      _ = ε / 2 * (j * 2 ^ (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-- Line 1809, second part: `2Tq^D/u → 0` as `j → ∞` for fixed `0 < q < 1`, `λ`, `γ`, uniformly in `r < 2^{j+1}` and in all
`u ≥ ½ λ γ^{k+r} w_{k+r}`. At `ε = q` this is the premise `2Tq^D ≤ q u` of (4.14). -/
theorem fast_pert {lam γ q : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, 12 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j → ∀ r : ℕ, r < 2 ^ (j + 1) → ∀ u : ℝ,
      1 / 2 * lam * γ ^ (wordLen (j ^ 2) + r) * fastWeight (wordLen (j ^ 2) + r) ≤ u →
        2 * (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2))) * q ^ 2 ^ (j ^ 2 - 1) ≤ ε * u := by
  have hlq : Real.log q < 0 := Real.log_neg hq hq1
  have hc : 0 < -Real.log q / 2 := by linarith
  obtain ⟨j₁, h12, h1⟩ := fast_log_ratio_little_o h0 hγ hγ1 hc
  obtain ⟨N, hN⟩ := exists_nat_ge (|Real.log (ε / 2)| / (-Real.log q / 2))
  refine ⟨max j₁ N, h12.trans (le_max_left _ _), fun j hj r hr u hu => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le (by have := fastWeight_pos (wordLen (j ^ 2) + r); positivity) hu
  have hT : 0 < γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) := mul_pos (pow_pos hγ _) (fastWeight_pos _)
  have h2 := h1 j ((le_max_left _ _).trans hj) r hr u hu
  have hjN : |Real.log (ε / 2)| / (-Real.log q / 2) ≤ j := hN.trans (by exact_mod_cast (le_max_right _ _).trans hj)
  rw [div_le_iff₀ hc] at hjN
  set D : ℕ := 2 ^ (j ^ 2 - 1) with hD
  have hDr : ((2 : ℝ) ^ (j ^ 2 - 1)) = (D : ℝ) := by rw [hD]; push_cast; rfl
  rw [hDr] at h2
  have hjD : (j : ℝ) ≤ D := by
    have h12' : 12 ≤ j := h12.trans ((le_max_left _ _).trans hj)
    have : j ≤ j ^ 2 - 1 := by have : 12 * j ≤ j ^ 2 := by nlinarith
                               omega
    exact_mod_cast this.trans Nat.lt_two_pow_self.le
  have h3 : -(Real.log (ε / 2)) ≤ D * (-Real.log q / 2) :=
    (neg_le_abs _).trans (hjN.trans (mul_le_mul_of_nonneg_right hjD hc.le))
  have h4 : Real.log (γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) / u * q ^ D) ≤ Real.log (ε / 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; linarith
  have h5 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h4
  have h6 := mul_le_mul_of_nonneg_right h5 hu0.le
  have e : γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) / u * q ^ D * u = γ ^ wordLen (j ^ 2) * fastWeight (wordLen (j ^ 2)) * q ^ D := by
    field_simp
  rw [e] at h6
  linarith

end SpinCorrelations

end
