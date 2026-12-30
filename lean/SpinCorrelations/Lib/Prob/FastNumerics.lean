module

public import SpinCorrelations.Lib.Prob.Asymptotics
public import SpinCorrelations.Lib.Chain.Families
public import SpinCorrelations.Definitions

/-! # The lower bounds for the fast family and their double logarithm (lines 1812-1821); the decay of the norms; the error term of the obstruction -/

@[expose] public section

namespace SpinCorrelations

open Filter Topology
open scoped Matrix.Norms.L2Operator

theorem fastWeight_pos (ℓ : ℕ) : 0 < fastWeight ℓ := Real.exp_pos _

/-- The expression of line 1816: `k + m (1 + |log q| + log m + k |log γ| + e^{(log k)²})`. -/
noncomputable def fastExponent (q γ : ℝ) (m k : ℕ) : ℝ :=
  k + m * (1 + |Real.log q| + Real.log m + k * |Real.log γ| + Real.exp (Real.log k ^ 2))

/-- Line 1812: `|log T| = k |log γ| + e^{(log k)²}` for `T = γ^k w_k`, `0 < γ ≤ 1`. -/
theorem abs_log_fast_T {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    |Real.log (γ ^ k * fastWeight k)| = k * |Real.log γ| + Real.exp (Real.log k ^ 2) := by
  have h1 : Real.log γ ≤ 0 := Real.log_nonpos hγ.le hγ1
  have h2 : Real.log (γ ^ k * fastWeight k) = k * Real.log γ - Real.exp (Real.log k ^ 2) := by
    rw [Real.log_mul (pow_pos hγ k).ne' (fastWeight_pos k).ne', Real.log_pow, fastWeight, Real.log_exp]; ring
  have h3 := Real.exp_pos (Real.log k ^ 2)
  have h4 : (k : ℝ) * Real.log γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h1
  rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos h1]; ring

/-- Lines 1812-1817, with the absolute constant `C = 4`: for `T = γ^k w_k` the bounds `2^{-2k-2} 2^{-6} (qT/(4m))^{2m}` (correlations; the first
factor is the fraction of eigenstates) and `½ (qT/(4m))^m` (spacing) are at least `exp(-4 [k + m (1 + |log q| + log m + k|log γ| + e^{(log k)²})])`. -/
theorem fast_lower_bounds {q γ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m k : ℕ} (hm : 1 ≤ m) (hk : 4 ≤ k) :
    Real.exp (-(4 * fastExponent q γ m k)) ≤
        (2 : ℝ)⁻¹ ^ (2 * k + 2) * ((2 : ℝ)⁻¹ ^ 6 * (q * (γ ^ k * fastWeight k) / (4 * m)) ^ (2 * m)) ∧
      Real.exp (-(4 * fastExponent q γ m k)) ≤ 1 / 2 * (q * (γ ^ k * fastWeight k) / (4 * m)) ^ m := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : 0 < γ ^ k * fastWeight k := mul_pos (pow_pos hγ k) (fastWeight_pos k)
  have hT1 : γ ^ k * fastWeight k ≤ 1 :=
    (mul_le_of_le_one_left (fastWeight_pos k).le (pow_le_one₀ hγ.le hγ1)).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))
  set w := q * (γ ^ k * fastWeight k) / (4 * m) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    have := mul_le_mul hq1 hT1 hT.le zero_le_one
    linarith
  have hlogT := abs_log_fast_T hγ hγ1 k
  rw [abs_of_nonpos (Real.log_nonpos hT.le hT1)] at hlogT
  have hlogw : Real.log w = -(|Real.log q| + (k * |Real.log γ| + Real.exp (Real.log k ^ 2)) + (2 * Real.log 2 + Real.log m)) := by
    rw [hw, Real.log_div (mul_pos hq hT).ne' (by positivity), Real.log_mul hq.ne' hT.ne',
      Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num) (show (m : ℝ) ≠ 0 by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, abs_of_nonpos (Real.log_nonpos hq.le hq1), ← hlogT]
    push_cast; ring
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm0
  have hS : 0 ≤ |Real.log q| + Real.log m + k * |Real.log γ| + Real.exp (Real.log k ^ 2) := by positivity
  have h1 : Real.exp (-(4 * fastExponent q γ m k)) ≤ (2 : ℝ)⁻¹ ^ (2 * k + 2) * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * m)) := by
    have e : (2 : ℝ)⁻¹ ^ (2 * k + 2) * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * m)) = Real.exp (-((2 * k + 8) * Real.log 2) + 2 * m * Real.log w) := by
      rw [← mul_assoc, ← pow_add, Real.exp_add]
      congr 1
      · rw [Real.exp_neg, inv_pow]
        congr 1
        rw [show ((2 : ℝ) * k + 8) = ((2 * k + 2 + 6 : ℕ) : ℝ) by push_cast; ring, Real.exp_natCast_mul, Real.exp_log two_pos]
      · rw [show (2 : ℝ) * m = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.exp_natCast_mul, Real.exp_log hw0]
    rw [e, Real.exp_le_exp, hlogw]
    unfold fastExponent
    set S := |Real.log q| + Real.log m + k * |Real.log γ| + Real.exp (Real.log k ^ 2) with hSd
    have e1 : (k : ℝ) + m * (1 + |Real.log q| + Real.log m + k * |Real.log γ| + Real.exp (Real.log k ^ 2)) = k + m * (1 + S) := by rw [hSd]; ring
    have e2 : |Real.log q| + (k * |Real.log γ| + Real.exp (Real.log k ^ 2)) + (2 * Real.log 2 + Real.log m) = S + 2 * Real.log 2 := by rw [hSd]; ring
    rw [e1, e2]
    have h3 : (m : ℝ) * Real.log 2 ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : 0 ≤ (m : ℝ) * S := mul_nonneg (by linarith) hS
    nlinarith
  refine ⟨h1, h1.trans ?_⟩
  have h2 : w ^ (2 * m) ≤ w ^ m := pow_le_pow_of_le_one hw0.le hw1 (by omega)
  have h3 : (2 : ℝ)⁻¹ ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : 0 ≤ w ^ (2 * m) := by positivity
  calc (2 : ℝ)⁻¹ ^ (2 * k + 2) * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * m)) ≤ 1 * ((2 : ℝ)⁻¹ ^ 6 * w ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 1 * (1 / 2 * w ^ (2 * m)) := by norm_num; nlinarith
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- Lines 1817-1821: for `C > 4` and fixed `q`, `γ` the expression above, with `m = j²`, `k = 4j² + 10`, `1 ≤ j ≤ log₂ s + 1` (so
`j = ⌈log₂ s⌉` and `j = ⌊log₂ s⌋` are covered), is at most `exp(C (log log s)²)` for all large `s`. With `y = log log s` one has
`log k ≤ 2y + 3`, and the logarithm of the expression is at most `4y² + O(y)`. -/
theorem fast_double_log {C : ℝ} (hC : 4 < C) (q γ : ℝ) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Real.logb 2 s + 1 →
      4 * fastExponent q γ (j ^ 2) (wordLen (j ^ 2)) ≤ Real.exp (C * Real.log (Real.log s) ^ 2) := by
  set Q := |Real.log q| with hQ
  set L := |Real.log γ| with hL
  set A := 4 * (17 + 4 * (1 + Q + 4 + 17 * L + 1)) with hA
  have hQ0 : 0 ≤ Q := abs_nonneg _
  have hL0 : 0 ≤ L := abs_nonneg _
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  set c := C - 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set y₀ := (25 + Real.log A) / c + 2 with hy₀
  refine ⟨Real.exp (Real.exp y₀), fun s hs j hj hjs => ?_⟩
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  set x := Real.log s with hx
  have hx0 : Real.exp y₀ ≤ x := (Real.le_log_iff_exp_le hs0).2 hs
  have hxp : 0 < x := (Real.exp_pos _).trans_le hx0
  set y := Real.log x with hy
  have hyy : y₀ ≤ y := (Real.le_log_iff_exp_le hxp).2 hx0
  have hy2 : 2 ≤ y := le_trans (by rw [hy₀]; have : 0 ≤ (25 + Real.log A) / c := by positivity
                                   linarith) hyy
  have hexy : Real.exp y = x := Real.exp_log hxp
  have hx4 : 4 ≤ x := by
    rw [← hexy]
    calc (4 : ℝ) ≤ (1 + 1) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 hy2
  -- the size of `j`, `m`, `k`
  have hl2' := Real.log_two_gt_d9
  have hj2 : (j : ℝ) ≤ 2 * x := by
    refine hjs.trans ?_
    rw [Real.logb, ← hx]
    have : x / Real.log 2 ≤ 3 / 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (((j ^ 2 : ℕ)) : ℝ) ≤ 4 * x ^ 2 := by push_cast; nlinarith
  have hm1 : (1 : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
  have hk : ((wordLen (j ^ 2) : ℕ) : ℝ) ≤ 17 * x ^ 2 := by
    have : ((wordLen (j ^ 2) : ℕ) : ℝ) = 4 * ((j ^ 2 : ℕ) : ℝ) + 10 := by unfold wordLen; push_cast; ring
    rw [this]; nlinarith
  have hk1 : (1 : ℝ) ≤ ((wordLen (j ^ 2) : ℕ) : ℝ) := by
    have : 1 ≤ wordLen (j ^ 2) := by unfold wordLen; omega
    exact_mod_cast this
  have hlogk : Real.log (wordLen (j ^ 2) : ℕ) ≤ 2 * y + 3 := by
    calc Real.log (wordLen (j ^ 2) : ℕ) ≤ Real.log (17 * x ^ 2) := Real.log_le_log (by linarith) hk
      _ = Real.log 17 + 2 * y := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hy]; push_cast; ring
      _ ≤ 3 + 2 * y := by
          have : Real.log 17 ≤ 3 := by
            rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            calc (17 : ℝ) ≤ 2.7 ^ 3 := by norm_num
              _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
          linarith
      _ = _ := by ring
  have hlogk0 := Real.log_nonneg hk1
  set E := Real.exp ((2 * y + 3) ^ 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEk : Real.exp (Real.log (wordLen (j ^ 2) : ℕ) ^ 2) ≤ E := Real.exp_le_exp.2 (pow_le_pow_left₀ hlogk0 hlogk 2)
  have hlogm : Real.log ((j ^ 2 : ℕ) : ℝ) ≤ 4 * x ^ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j ^ 2 : ℕ) : ℝ) by linarith)]
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hEx : 1 ≤ x ^ 2 * E := one_le_mul_of_one_le_of_one_le hx2 hE1
  -- everything is at most `A x⁴ E`
  have hin : 1 + Q + Real.log ((j ^ 2 : ℕ) : ℝ) + (wordLen (j ^ 2) : ℕ) * L + Real.exp (Real.log (wordLen (j ^ 2) : ℕ) ^ 2) ≤
      (1 + Q + 4 + 17 * L + 1) * (x ^ 2 * E) := by
    have b1 : 1 + Q ≤ (1 + Q) * (x ^ 2 * E) := le_mul_of_one_le_right (by linarith) hEx
    have b2 : 4 * x ^ 2 ≤ 4 * (x ^ 2 * E) := by nlinarith
    have b3 : (wordLen (j ^ 2) : ℕ) * L ≤ 17 * L * (x ^ 2 * E) := by
      calc ((wordLen (j ^ 2) : ℕ) : ℝ) * L ≤ 17 * x ^ 2 * L := mul_le_mul_of_nonneg_right hk hL0
        _ = 17 * L * (x ^ 2 * 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 (by positivity)) (by positivity)
    have b4 : E ≤ x ^ 2 * E := le_mul_of_one_le_left (by linarith) hx2
    linarith
  have hB0 : 0 ≤ (1 + Q + 4 + 17 * L + 1) * (x ^ 2 * E) := by positivity
  have hall : 4 * fastExponent q γ (j ^ 2) (wordLen (j ^ 2)) ≤ A * (x ^ 4 * E) := by
    unfold fastExponent
    have c1 := mul_le_mul hm hin (by have := Real.log_nonneg hm1; positivity) (by positivity)
    have c2 : (17 : ℝ) * x ^ 2 ≤ 17 * (x ^ 4 * E) := by
      calc (17 : ℝ) * x ^ 2 = 17 * (x ^ 2 * 1) := by ring
        _ ≤ 17 * (x ^ 2 * (x ^ 2 * E)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEx (by positivity)) (by norm_num)
        _ = _ := by ring
    calc _ ≤ 4 * (17 * x ^ 2 + 4 * x ^ 2 * ((1 + Q + 4 + 17 * L + 1) * (x ^ 2 * E))) :=
          mul_le_mul_of_nonneg_left (add_le_add hk c1) (by norm_num)
      _ ≤ 4 * (17 * (x ^ 4 * E) + 4 * x ^ 2 * ((1 + Q + 4 + 17 * L + 1) * (x ^ 2 * E))) := by linarith
      _ = _ := by rw [hA]; ring
  refine hall.trans ?_
  have e : A * (x ^ 4 * E) = Real.exp (Real.log A + (4 * y + (2 * y + 3) ^ 2)) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_add, ← hE, ← hexy, ← Real.exp_nat_mul]; push_cast; rfl
  rw [e, Real.exp_le_exp]
  have f1 : 25 + Real.log A ≤ c * y := by
    have : (25 + Real.log A) / c ≤ y := by rw [hy₀] at hyy; linarith
    rw [div_le_iff₀ hc0] at this; linarith
  have f2 : (25 + Real.log A) * y ≤ c * y * y := mul_le_mul_of_nonneg_right f1 (by linarith)
  have f3 : C = c + 4 := by rw [hc]; ring
  rw [f3]
  nlinarith

/-- Lines 1752-1758: `e^{ℓ^p} sup_{λ ∈ [0,1]} ‖W_ℓ(λ)‖ → 0` for every `p`; the norms at one length are bounded. From lines 1770-1779. -/
theorem fastW_decay_aux :
    (∀ ℓ : ℕ, BddAbove (Set.range fun lam : unitInterval => ‖fastW lam ℓ‖)) ∧
      ∀ p : ℝ, Tendsto (fun ℓ : ℕ => Real.exp ((ℓ : ℝ) ^ p) * ⨆ lam : unitInterval, ‖fastW lam ℓ‖) atTop (𝓝 0) := by
  constructor
  · intro ℓ
    rcases lt_or_ge 2 ℓ with h | h
    · exact ⟨fastWeight ℓ, by rintro _ ⟨lam, rfl⟩; exact (norm_fastW_le lam.2.1 lam.2.2 h).1⟩
    · refine ⟨‖fastW 0 ℓ‖, ?_⟩
      rintro _ ⟨lam, rfl⟩
      change ‖fastW (lam : ℝ) ℓ‖ ≤ _
      refine le_of_eq ?_
      rw [show fastW (lam : ℝ) ℓ = fastW 0 ℓ by
        match ℓ, h with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl]
  · intro p
    refine squeeze_zero' (Eventually.of_forall fun ℓ => mul_nonneg (Real.exp_pos _).le (Real.iSup_nonneg fun _ => norm_nonneg _)) ?_
      (Real.tendsto_exp_atBot.comp (tendsto_rpow_sub_exp_log_sq p))
    filter_upwards [eventually_gt_atTop 2] with ℓ hℓ
    have h1 : ⨆ lam : unitInterval, ‖fastW lam ℓ‖ ≤ fastWeight ℓ := ciSup_le fun lam => (norm_fastW_le lam.2.1 lam.2.2 hℓ).1
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Function.comp, fastWeight]
    rw [← Real.exp_add, sub_eq_add_neg]

/-- Lines 1832-1834: `exp((5/α)(log log n)²) = o(n)`; the constant plays no part. -/
theorem fast_error_little_o (K : ℝ) : Tendsto (fun n : ℕ => Real.exp (K * Real.log (Real.log n) ^ 2) / n) atTop (𝓝 0) := by
  have h := (tendsto_exp_loglog_sq_div_rpow_aux K one_pos).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.rpow_one] using h

end SpinCorrelations

end
