module

public import SpinCorrelations.Lib.Prob.CloseLevels
public import SpinCorrelations.Lib.Prob.Numerics

/-! # Small spacings of `H_n` for the interaction `W(λ)` -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

/-- `2 t q^D < e^{-(a+1)s}` for `q = e^{-2a-4}`, `t ≤ 1`, `D = 2^{m-1} ≥ s/2`, `m = ⌈log₂ s⌉` (lines 734-735, 760). -/
theorem two_mul_level_lt {a s T : ℝ} (ha : 0 ≤ a) (hs : 129 ≤ s) (hT : T ≤ 1) {m : ℕ}
    (hm : m = ⌈Real.logb 2 s⌉₊) :
    2 * (T * Real.exp (-2 * a - 4) ^ 2 ^ (m - 1)) < Real.exp (-((a + 1) * s)) := by
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  have h1 : s ≤ 2 * (2 ^ (m - 1) : ℕ) := by
    have h2 : s ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow one_lt_two (by linarith), hm]; exact Nat.le_ceil _
    rw [Real.rpow_natCast] at h2
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact h2
  have h3 : T * Real.exp (-2 * a - 4) ^ 2 ^ (m - 1) ≤ Real.exp (-((a + 2) * s)) := by
    refine (mul_le_of_le_one_left (by positivity) hT).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h4 : Real.exp (-((a + 1) * s)) = Real.exp (-((a + 2) * s)) * Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : 2 < Real.exp s := by linarith [Real.add_one_le_exp s]
  rw [h4]
  nlinarith [Real.exp_pos (-((a + 2) * s))]

/-- Lines 737-751 and 758-767 for the interaction `W(λ)`, any real `λ`. Let `s ≥ n`, `s ≥ 129` be real, `m = ⌈log₂ s⌉`
with `k_m ≤ n`, and `q = e^{-2a-4}`, `a ≥ 0`. Then with probability at least `e^{-15(1+a+|log γ|)(log s)²}` two levels are closer
than `e^{-(a+1)s}`, also in the sector with the magnetization of any configuration of `n - k_m` spins. For `s = n` this gives
(1.4), and `a = 0` is (2.24). -/
theorem mainW_spacing_aux (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {a s : ℝ} (ha : 0 ≤ a) (hs : 129 ≤ s)
    {n m : ℕ} (hns : (n : ℝ) ≤ s) (hm : m = ⌈Real.logb 2 s⌉₊) (hfit : 0 + wordLen m ≤ n)
    (ρ₀ : RestConfig (block n 0 (wordLen m))) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log s ^ 2)) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-((a + 1) * s))} ∧
      Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log s ^ 2)) ≤
        (disorderMeasure n).real {ω | HasCloseLevels (sectorPart (restMag ρ₀) (hamiltonian (mainW lam) γ ω))
          (Real.exp (-((a + 1) * s)))} := by
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  have hn : n ≤ 2 ^ m := by
    have h2 : s ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow one_lt_two (by linarith), hm]; exact Nat.le_ceil _
    rw [Real.rpow_natCast] at h2
    exact_mod_cast hns.trans h2
  have hw : (mainFamily lam).wordWt (wordLen m) = 1 := rfl
  have key := half_mul_pow_le_prob_closeLevels (mainFamily lam) (j := m) hm8 (a := 0) hfit hn hγ hγ8
    (q := Real.exp (-2 * a - 4)) (δ := Real.exp (-((a + 1) * s))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith))
    (by
      change 2 * (γ ^ wordLen m * (mainFamily lam).wordWt (wordLen m) * _) < _
      rw [hw, mul_one]
      exact two_mul_level_lt ha hs (pow_le_one₀ hγ.le (by linarith)) hm) ρ₀
  have hnum := exp_neg_fifteen_le hs ha hγ (by linarith) hm
  rw [mainW_eq]
  change (1 / 2 * (Real.exp (-2 * a - 4) * (γ ^ wordLen m * (mainFamily lam).wordWt (wordLen m)) / (4 * m)) ^ m ≤ _) ∧
    (1 / 2 * (Real.exp (-2 * a - 4) * (γ ^ wordLen m * (mainFamily lam).wordWt (wordLen m)) / (4 * m)) ^ m ≤ _) at key
  rw [hw, mul_one] at key
  exact ⟨hnum.trans key.1, hnum.trans key.2⟩

theorem HasCloseLevels.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {δ δ' : ℝ}
    (h : HasCloseLevels A δ) (hδ : δ ≤ δ') : HasCloseLevels A δ' := by
  obtain ⟨a, b, h1, h2⟩ := h
  exact ⟨a, b, h1, h2.trans_le hδ⟩

/-- The case `s = n`: the hypotheses of `mainW_spacing_aux`, and `e^{-(a+1)n} ≤ e^{-an}` (lines 723-724, 735). -/
theorem main_word_fits {n : ℕ} (hn : 129 ≤ n) : 0 + wordLen ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ n := by
  have h := (clog_word_fits hn).2.1
  rw [zero_add]
  have e : ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := by
    exact_mod_cast Real.natCeil_logb_natCast 2 n
  rwa [e]

theorem exp_level_le (a : ℝ) (n : ℕ) : Real.exp (-((a + 1) * n)) ≤ Real.exp (-(a * n)) :=
  Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

end SpinCorrelations

end
