module

public import SpinCorrelations.Lib.Rot.Count
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The numerical series of Section 3: `∑ k_m γ^{k_m/6}` and `∑ j γ^{5j/6}`. -/

@[expose] public section

namespace SpinCorrelations

variable {n : ℕ} {γ : ℝ}

/-- `γ^x ≤ 2^{-3x}` for `γ ≤ 1/8`, `x ≥ 0`. -/
theorem rpow_le_two_rpow (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {x : ℝ} (hx : 0 ≤ x) :
    γ ^ x ≤ (2 : ℝ) ^ (-(3 * x)) := by
  calc γ ^ x ≤ (1 / 8 : ℝ) ^ x := Real.rpow_le_rpow hγ.le hγ8 hx
    _ = ((2 : ℝ) ^ (-3 : ℝ)) ^ x := by
        congr 1
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
    _ = _ := by rw [← Real.rpow_mul (by norm_num)]; ring_nf

theorem wordLen_shift_rpow (j : ℕ) :
    (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) = (2 : ℝ)⁻¹ ^ 21 * (1 / 4 : ℝ) ^ j := by
  have : -((wordLen (j + 8) : ℝ) / 2) = ((-(21 + 2 * j : ℕ) : ℤ) : ℝ) := by
    simp only [wordLen]; push_cast; ring
  rw [this, Real.rpow_intCast, zpow_neg, zpow_natCast, pow_add, pow_mul, mul_inv, inv_pow,
    ← inv_pow (2 ^ 2)]
  norm_num

theorem hasSum_wordLen_shift :
    HasSum (fun j : ℕ => (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)))
      ((2 : ℝ)⁻¹ ^ 21 * (56 + 16 / 9)) := by
  have h1 : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ j) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : HasSum (fun j : ℕ => (j : ℝ) * (1 / 4 : ℝ) ^ j) ((1 / 4) / (1 - 1 / 4) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have h3 := ((h1.mul_left 42).add (h2.mul_left 4)).mul_left ((2 : ℝ)⁻¹ ^ 21)
  convert h3 using 1
  · funext j
    rw [wordLen_shift_rpow]
    simp only [wordLen]; push_cast; ring
  · norm_num

theorem wordLen_mul_rpow_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) ≤
      (wordLen m : ℝ) * (2 : ℝ) ^ (-((wordLen m : ℝ) / 2)) := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (rpow_le_two_rpow hγ hγ8 (by positivity)).trans_eq ?_
  ring_nf

theorem summable_wordLen_shift (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun j : ℕ => (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => wordLen_mul_rpow_le hγ hγ8 (j + 8))
    hasSum_wordLen_shift.summable

/-- Lines 1114-1117, (3.22): the series `∑_{m ≥ 8} k_m γ^{k_m/6}` converges and is at most
`∑_{m ≥ 8} k_m 2^{-k_m/2} = 2^{-21} (56 + 16/9) < 3·10⁻⁵`. The index is `m = j + 8`. -/
theorem tsum_wordLen_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun j : ℕ => (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ∧
      ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6) ≤
        ∑' j : ℕ, (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) ∧
      ∑' j : ℕ, (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) =
        (2 : ℝ)⁻¹ ^ 21 * (56 + 16 / 9) ∧
      (2 : ℝ)⁻¹ ^ 21 * (56 + 16 / 9) < 3 * (10 : ℝ)⁻¹ ^ 5 :=
  ⟨summable_wordLen_shift hγ hγ8,
    (summable_wordLen_shift hγ hγ8).tsum_le_tsum (fun j => wordLen_mul_rpow_le hγ hγ8 (j + 8))
      hasSum_wordLen_shift.summable,
    hasSum_wordLen_shift.tsum_eq, by norm_num⟩

/-- The finite form used below: over any finite set of sizes `m ≥ 8`. -/
theorem sum_wordLen_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {s : Finset ℕ} (hs : ∀ m ∈ s, 8 ≤ m) :
    ∑ m ∈ s, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) ≤ 3 * (10 : ℝ)⁻¹ ^ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := tsum_wordLen_le hγ hγ8
  refine le_trans ?_ (h2.trans (h3.trans_lt h4).le)
  have : s = (s.image fun m => m - 8).image fun j => j + 8 := by
    rw [Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr fun m hm => (Nat.sub_add_cancel (hs m hm)).symm
  rw [this, Finset.sum_image fun a _ b _ h => by simpa using h]
  exact h1.sum_le_tsum _ fun _ _ => by positivity

/-- `I` has the length of a word with `m ≥ 8`; all other intervals carry no rotation. -/
def Interval.IsWordLength (I : Interval n) : Prop := ∃ m, 8 ≤ m ∧ I.len = wordLen m

open Classical in
/-- The sum over the word intervals containing a site is a sum over the word lengths up to `n`. -/
theorem sum_word_intervals_le (x : Fin n) (p : Interval n → Prop) {f : ℕ → ℝ}
    (hf : ∀ j, 0 ≤ f j) {d : ℕ} (hp : ∀ I, p I → I.IsWordLength ∧ d ≤ I.len) :
    ∑ I : Interval n with x ∈ I.sites ∧ p I, f I.len ≤
      ∑ m ∈ (Finset.Icc 8 n).filter (fun m => d ≤ wordLen m), (wordLen m : ℝ) * f (wordLen m) := by
  set s := (Finset.Icc 8 n).filter (fun m => d ≤ wordLen m)
  calc _ ≤ ∑ I : Interval n with x ∈ I.sites ∧ I.len ∈ s.image wordLen, f I.len := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf _
        intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
        obtain ⟨⟨m, hm, hI'⟩, hd⟩ := hp I hI.2
        refine ⟨hI.1, Finset.mem_image.2 ⟨m, ?_, hI'.symm⟩⟩
        have := I.len_le
        simp only [s, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hm, ?_⟩, hI' ▸ hd⟩
        rw [hI'] at this
        simp only [wordLen] at this
        omega
    _ ≤ ∑ j ∈ s.image wordLen, (j : ℝ) * f j := sum_intervals_mem_le x _ fun j _ => hf j
    _ = _ := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simp only [wordLen] at h
        omega

/-- Not in the paper: for `c = 1/6` and `0 < γ ≤ 1/8` the constants of conclusion (iii) are numerical:
`1/(1-γ) ≤ 8/7`, `∑_j j γ^{5j/6} ≤ 0.27`, and both are at most `2.001`. -/
theorem constants_iii_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (1 - γ)⁻¹ ≤ 8 / 7 ∧ ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - 1 / 6 : ℝ) * (j : ℝ)) ≤ 0.27 ∧
      (1 - γ)⁻¹ ≤ 2.001 ∧ ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - 1 / 6 : ℝ) * (j : ℝ)) ≤ 2.001 := by
  have h1 : (1 - γ)⁻¹ ≤ 8 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  set y := γ ^ (1 - 1 / 6 : ℝ) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos hγ _
  have y1 : y ≤ 0.1768 := by
    refine (rpow_le_two_rpow hγ hγ8 (by norm_num)).trans ?_
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (-(3 * (1 - 1 / 6 : ℝ)) * ((2 : ℕ) : ℝ)) = ((-5 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  have h2 : ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - 1 / 6 : ℝ) * (j : ℝ)) = y / (1 - y) ^ 2 := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg y0.le]; linarith : ‖y‖ < 1)]
    refine tsum_congr fun j => ?_
    rw [Real.rpow_mul hγ.le, Real.rpow_natCast]
  have h3 : y / (1 - y) ^ 2 ≤ 0.27 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  exact ⟨h1, h2 ▸ h3, h1.trans (by norm_num), h2 ▸ h3.trans (by norm_num)⟩

end SpinCorrelations
