module

public import SpinCorrelations.Lib.Prob.Numerics
public import SpinCorrelations.Lib.Rot.Conditioning
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Two assertions of the running text: lines 1478-1479 and 1660

No other file needs these theorems. -/

@[expose] public section

namespace SpinCorrelations

open Filter
open scoped Topology

/-- Lines 1478-1479, the three facts used for the display 1471-1477, for `r ≥ 256` and the actual `m = ⌊log₂ r⌋`, `k = k_m = 4m + 10`:
`8 ≤ m ≤ log₂ r`, `k + 8 ≤ 25m/4`, `log(4m) ≤ m/2`. -/
theorem floor_log_facts {r : ℕ} (hr : 256 ≤ r) :
    Nat.log 2 r = ⌊Real.logb 2 r⌋₊ ∧ (8 ≤ Nat.log 2 r ∧ (Nat.log 2 r : ℝ) ≤ Real.logb 2 r) ∧
      (wordLen (Nat.log 2 r) : ℝ) + 8 ≤ 25 * (Nat.log 2 r : ℝ) / 4 ∧
      Real.log (4 * (Nat.log 2 r : ℝ)) ≤ (Nat.log 2 r : ℝ) / 2 := by
  have h8 : 8 ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)
  have h8' : (8 : ℝ) ≤ Nat.log 2 r := by exact_mod_cast h8
  have hf : Nat.log 2 r = ⌊Real.logb 2 r⌋₊ := by
    have := Real.natFloor_logb_natCast 2 r
    rw [Nat.cast_ofNat] at this
    exact this.symm
  refine ⟨hf, ⟨h8, ?_⟩, ?_, log_four_mul_le h8⟩
  · rw [hf]
    exact Nat.floor_le (Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ r by omega)))
  · unfold wordLen; push_cast; linarith

/-- For `n ≥ 129`, `r = n - 4⌈log₂ n⌉ - 10` and `m = ⌊log₂ r⌋`: `log₂ n - 2 < m ≤ log₂ n`, since `n/2 ≤ r ≤ n`. -/
theorem obstruction_log_bounds {n : ℕ} (hn : 129 ≤ n) :
    Real.logb 2 n - 2 < (Nat.log 2 (obstructionDist n) : ℝ) ∧ (Nat.log 2 (obstructionDist n) : ℝ) ≤ Real.logb 2 n := by
  have h1 := (le_two_mul_obstructionDist hn).1
  have h2 : obstructionDist n ≤ n := by unfold obstructionDist; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set m := Nat.log 2 (obstructionDist n) with hm
  constructor
  · have h3 : n < 2 ^ (m + 2) := by
      have := Nat.lt_pow_succ_log_self one_lt_two (obstructionDist n)
      rw [← hm] at this
      rw [pow_succ]; simp only [Nat.succ_eq_add_one] at this; omega
    have h4 : (n : ℝ) < 2 ^ ((m : ℝ) + 2) := by
      have : (n : ℝ) < 2 ^ (m + 2) := by exact_mod_cast h3
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat] at this
    have := (Real.logb_lt_iff_lt_rpow one_lt_two hn0).2 h4
    linarith
  · rw [Real.le_logb_iff_rpow_le one_lt_two hn0, Real.rpow_natCast]
    exact_mod_cast (Nat.pow_log_le_self 2 (show obstructionDist n ≠ 0 by omega)).trans h2

/-- Part of line 1660: the assertion `m ∼ log₂ n`, with `m = ⌊log₂ r⌋` and `r = n - 4⌈log₂ n⌉ - 10` (lines 1499-1500): `m / log₂ n → 1`, also written with the
relation `∼` of Mathlib. -/
theorem obstruction_log_equivalent :
    Tendsto (fun n : ℕ => (Nat.log 2 (obstructionDist n) : ℝ) / Real.logb 2 n) atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (Nat.log 2 (obstructionDist n) : ℝ)) fun n : ℕ => Real.logb 2 n := by
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => 1 - 2 / Real.logb 2 (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlog)
  have h1 : Tendsto (fun n : ℕ => (Nat.log 2 (obstructionDist n) : ℝ) / Real.logb 2 n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 129, hlog.eventually_gt_atTop 0] with n hn h0
      rw [le_div_iff₀ h0, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
      exact (obstruction_log_bounds hn).1.le
    · filter_upwards [eventually_ge_atTop 129, hlog.eventually_gt_atTop 0] with n hn h0
      exact (div_le_one h0).2 (obstruction_log_bounds hn).2
  refine ⟨h1, (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 h1⟩
  filter_upwards [hlog.eventually_gt_atTop 0] with n h0 using h0.ne'

end SpinCorrelations

end
