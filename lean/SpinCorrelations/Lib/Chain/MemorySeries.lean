module

public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The series `∑_{m ≥ 8} k_m 2^{m - k_m}` (lines 1689, 1710) -/

@[expose] public section

namespace SpinCorrelations

/-- The integers `m ≥ 8`, enumerated. -/
def shiftEight : ℕ ≃ {m : ℕ // 8 ≤ m} where
  toFun i := ⟨i + 8, by omega⟩
  invFun m := m - 8
  left_inv i := by simp
  right_inv m := Subtype.ext (by have := m.2; simp only; omega)

/-- Lines 81, 196, 314-315: `∑_{m ≥ 8} k_m 2^{m-k_m} = 2^{-34} (48 + 32/49) < 1/2`, so the right side of (5.1) is
positive. -/
theorem hasSum_memory :
    HasSum (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)))
        ((2 : ℝ)⁻¹ ^ 34 * (48 + 32 / 49)) ∧
      (2 : ℝ)⁻¹ ^ 34 * (48 + 32 / 49) < 1 / 2 := by
  constructor
  · rw [← shiftEight.hasSum_iff]
    have h1 : HasSum (fun i : ℕ => (i : ℝ) * (1 / 8 : ℝ) ^ i) ((1 / 8) / (1 - 1 / 8) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
    have h2 : HasSum (fun i : ℕ => (1 / 8 : ℝ) ^ i) (1 - 1 / 8)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by norm_num)
    have h3 := (((h1.mul_left 4).add (h2.mul_left 42)).mul_left ((2 : ℝ)⁻¹ ^ 34))
    convert h3 using 1
    · funext i
      have e : (((i + 8 : ℕ) : ℤ) - (wordLen (i + 8) : ℤ)) = -((3 * i + 34 : ℕ) : ℤ) := by
        unfold wordLen; push_cast; ring
      simp only [Function.comp, shiftEight, Equiv.coe_fn_mk]
      rw [e, zpow_neg, zpow_natCast, pow_add, pow_mul, mul_inv, ← inv_pow, ← inv_pow]
      unfold wordLen
      push_cast
      norm_num
      ring
    · norm_num
  · norm_num

theorem memory_term_nonneg (m : ℕ) : 0 ≤ (wordLen m : ℝ) * (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ)) := by positivity

end SpinCorrelations

end
