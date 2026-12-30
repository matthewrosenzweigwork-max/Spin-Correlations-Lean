module

public import SpinCorrelations.Lib.Rot.Instance
public import SpinCorrelations.Lib.Rot.Conditioning

/-! Five printed chains of Section 3 and of the remark on conditioning with every member and relation, for the actual objects: lines 1002-1005, 1075,
1114-1118, 1136-1141 and 1665. No theorem uses this file. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory WithLp Filter
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} (F : WordFamily) {γ : ℝ}

/-- Lines 1001-1005, (3.8), lines 1002-1005, with every printed member, for the rotation of a word interval `I` of length `k = k_m` off `B_I`; `u` is the
rotation on `𝓚_m` and `normSqVec w = ‖w‖²`:
`‖U_I - 1‖ ≤ ‖u - 1‖ ≤ (∑_s ‖(u - 1)|s⟩‖²)^{1/2} ≤ 3·2^{m/2} γ^{k/2} ≤ 3 γ^{k/3}`. -/
theorem WordFamily.rot_near_chain (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) {I : Interval n} (hI : ω ∉ badEvent γ I)
    (h : I.IsWordLength) {u : Matrix (SignVec (I.wordSize h)) (SignVec (I.wordSize h)) ℂ}
    (hu : u = rotU (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (F.coef γ ω I)) :
    (F.rot γ ω).U I = rotAt n (I.wordSize h) I.first (I.first_add_wordSize_le h) u ∧
      ‖(F.rot γ ω).U I - 1‖ ≤ ‖u - 1‖ ∧
      ‖u - 1‖ ≤ √(∑ s, normSqVec ((u - 1) *ᵥ ket s)) ∧
      √(∑ s, normSqVec ((u - 1) *ᵥ ket s)) ≤ 3 * 2 ^ ((I.wordSize h : ℝ) / 2) * γ ^ ((I.len : ℝ) / 2) ∧
      3 * 2 ^ ((I.wordSize h : ℝ) / 2) * γ ^ ((I.len : ℝ) / 2) ≤ 3 * γ ^ ((I.len : ℝ) / 3) := by
  have h8 := I.eight_le_wordSize h
  have hl := I.len_eq_wordSize h
  have hU := (F.rot_U γ ω I).1 h
  rw [← hu] at hU
  obtain ⟨ht, htk⟩ := F.coef_mem hγ.le ω I
  have hg := not_lt.1 fun hlt => hI ⟨I.wordSize h, hl, h8, hlt⟩
  rw [hl] at htk ⊢
  obtain ⟨h1, h2⟩ := sqrt_two_pow_mul_le hγ hγ8 (I.wordSize h)
  refine ⟨hU, ?_, norm_le_sqrt_sum_normSqVec _, le_trans (Real.sqrt_le_sqrt ?_) h1, h2⟩
  · rw [hU]; exact norm_rotAt_sub_one_le _
  have hg0 : 0 < γ ^ ((wordLen (I.wordSize h) : ℝ) / 2) := Real.rpow_pos_of_pos hγ _
  have hsq : (γ ^ ((wordLen (I.wordSize h) : ℝ) / 2)) ^ 2 = γ ^ wordLen (I.wordSize h) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hg2 : γ ^ ((wordLen (I.wordSize h) : ℝ) / 2) ≤ 1 / 2 := by
    have h3 : (1 : ℝ) ≤ (wordLen (I.wordSize h) : ℝ) / 2 := by
      have : (2 : ℝ) ≤ wordLen (I.wordSize h) := by exact_mod_cast (by unfold wordLen; omega : 2 ≤ wordLen (I.wordSize h))
      linarith
    calc _ ≤ γ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ (by linarith) h3
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; linarith
  refine (Finset.sum_le_card_nsmul _ _ (8 * (γ ^ ((wordLen (I.wordSize h) : ℝ) / 2)) ^ 2) fun s _ => ?_).trans (le_of_eq (by simp))
  obtain ⟨x, -, -, -, h3, h4, h5, h6⟩ := normSqVec_rotU_sub_le (v := effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h))
    (t := F.coef γ ω I) (by omega) ht hg0 hg2 (by rw [hsq]; exact htk) (fun s s' hs => by
      refine hg.trans ((gap_diagonal_le _ hs).trans (le_of_eq ?_))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) s
  rw [hu, h3]
  exact h4.trans (h5.le.trans h6)

/-- Line 1075, for the rotations of the chain, all intervals `I` and all operators `O`: `Δ_I O = U_I† O U_I - O = (U_I† - 1) O U_I + O (U_I - 1)`; and the
same with `U_I†` for `U_I`, for the other direction of conjugation. -/
theorem WordFamily.rot_conj_sub_eq (γ : ℝ) (ω : Disorder n) (I : Interval n) (O : Op n) :
    ((F.rot γ ω).delta I O = ((F.rot γ ω).U I)ᴴ * O * (F.rot γ ω).U I - O ∧
      ((F.rot γ ω).U I)ᴴ * O * (F.rot γ ω).U I - O =
        (((F.rot γ ω).U I)ᴴ - 1) * O * (F.rot γ ω).U I + O * ((F.rot γ ω).U I - 1)) ∧
    (F.rot γ ω).adj.delta I O = (F.rot γ ω).U I * O * ((F.rot γ ω).U I)ᴴ - O ∧
      (F.rot γ ω).U I * O * ((F.rot γ ω).U I)ᴴ - O =
        ((F.rot γ ω).U I - 1) * O * ((F.rot γ ω).U I)ᴴ + O * (((F.rot γ ω).U I)ᴴ - 1) := by
  refine ⟨⟨rfl, by noncomm_ring⟩, ?_, by noncomm_ring⟩
  rw [RotationSystem.delta_apply]
  show ((F.rot γ ω).U I)ᴴᴴ * O * ((F.rot γ ω).U I)ᴴ - O = _
  rw [conjTranspose_conjTranspose]

/-- Lines 1096-1120, (3.22), lines 1114-1118, with every printed member; the index is `m = j + 8`, and all three series converge:
`∑_{m ≥ 8} k_m γ^{k_m/6} ≤ ∑_{m ≥ 8} k_m 2^{-k_m/2} = 2^{-21} ∑_{j ≥ 0} (42 + 4j) 4^{-j} < 3·10⁻⁵`. -/
theorem k_sum_chain (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (Summable (fun j : ℕ => (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ∧
      Summable (fun j : ℕ => (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2))) ∧
      Summable fun j : ℕ => (42 + 4 * (j : ℝ)) * (4 : ℝ) ^ (-(j : ℤ))) ∧
    ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6) ≤
      ∑' j : ℕ, (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) ∧
    ∑' j : ℕ, (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) =
      (2 : ℝ) ^ (-21 : ℤ) * ∑' j : ℕ, (42 + 4 * (j : ℝ)) * (4 : ℝ) ^ (-(j : ℤ)) ∧
    (2 : ℝ) ^ (-21 : ℤ) * ∑' j : ℕ, (42 + 4 * (j : ℝ)) * (4 : ℝ) ^ (-(j : ℤ)) < 3 * (10 : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := tsum_wordLen_le hγ hγ8
  have h0 : (2 : ℝ) ^ (-21 : ℤ) ≠ 0 := by positivity
  have e (j : ℕ) : (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) =
      (2 : ℝ) ^ (-21 : ℤ) * ((42 + 4 * (j : ℝ)) * (4 : ℝ) ^ (-(j : ℤ))) := by
    have e1 : (4 : ℝ) ^ (-(j : ℤ)) = (1 / 4 : ℝ) ^ j := by rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow]
    have e2 : (2 : ℝ) ^ (-21 : ℤ) = (2 : ℝ)⁻¹ ^ 21 := by norm_num
    rw [wordLen_shift_rpow, e1, e2]
    simp only [wordLen]; push_cast; ring
  have hs := hasSum_wordLen_shift.summable
  have e' : ∑' j : ℕ, (wordLen (j + 8) : ℝ) * (2 : ℝ) ^ (-((wordLen (j + 8) : ℝ) / 2)) =
      (2 : ℝ) ^ (-21 : ℤ) * ∑' j : ℕ, (42 + 4 * (j : ℝ)) * (4 : ℝ) ^ (-(j : ℤ)) := by
    rw [← tsum_mul_left]; exact tsum_congr e
  refine ⟨⟨h1, hs, (summable_mul_left_iff h0).1 (hs.congr e)⟩, h2, e', ?_⟩
  rw [← e', h3]
  refine h4.trans_eq ?_
  norm_num

/-- Lines 1136-1141, the display and the sentence after it, for the rotations of the chain, `ψ = U|σ⟩`, any interval `I` and contractions `A`, `B`: for
`O = A, B, AB`, `|⟨ψ,Oψ⟩ - ⟨U_I†ψ, O U_I†ψ⟩| ≤ 2‖O‖ ‖(1 - U_I†)ψ‖ ≤ 2‖U_I - 1‖`; the product of the expectations of `A` and `B` changes by at most
`4‖U_I - 1‖`; so the covariance changes by at most `6‖U_I - 1‖`. -/
theorem WordFamily.rot_expectation_chain (γ : ℝ) (ω : Disorder n) (σ : Config n) (I : Interval n) {A B : Op n} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) {ψ φ : Config n → ℂ} (hψ : ψ = (F.rot γ ω).total *ᵥ ket σ) (hφ : φ = ((F.rot γ ω).U I)ᴴ *ᵥ ψ) :
    (∀ O : Op n, O = A ∨ O = B ∨ O = A * B →
      ‖braket ψ (O *ᵥ ψ) - braket φ (O *ᵥ φ)‖ ≤
          2 * ‖O‖ * ‖(toLp 2 ((1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ) : EuclideanSpace ℂ (Config n))‖ ∧
        2 * ‖O‖ * ‖(toLp 2 ((1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ) : EuclideanSpace ℂ (Config n))‖ ≤ 2 * ‖(F.rot γ ω).U I - 1‖) ∧
      ‖braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ) - braket φ (A *ᵥ φ) * braket φ (B *ᵥ φ)‖ ≤ 4 * ‖(F.rot γ ω).U I - 1‖ ∧
      ‖cov ψ A B - cov φ A B‖ ≤ 6 * ‖(F.rot γ ω).U I - 1‖ := by
  have hψ1 : braket ψ ψ = 1 := by rw [hψ]; exact (F.rot γ ω).braket_prodOn_ket _ σ
  have hφ1 : braket φ φ = 1 := by
    rw [hφ, hψ, mulVec_mulVec, RotationSystem.conjTranspose_mul_total]
    exact (F.rot γ ω).braket_prodOn_ket _ σ
  have e : ψ - φ = (1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ := by rw [hφ, sub_mulVec, one_mulVec]
  have hN : ‖(toLp 2 ((1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ) : EuclideanSpace ℂ (Config n))‖ ≤ ‖(F.rot γ ω).U I - 1‖ := by
    have h1 := Matrix.l2_opNorm_mulVec (1 - ((F.rot γ ω).U I)ᴴ) (toLp 2 ψ : EuclideanSpace ℂ (Config n))
    have h2 : 1 - ((F.rot γ ω).U I)ᴴ = -((F.rot γ ω).U I - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one, neg_sub]
    rw [norm_toLp_of_unit hψ1, mul_one] at h1
    refine le_trans (by simpa using h1) (le_of_eq ?_)
    rw [h2, norm_neg, l2_opNorm_conjTranspose]
  have hAB : ‖A * B‖ ≤ 1 :=
    (norm_mul_le A B).trans ((mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1))
  have key : ∀ O : Op n, ‖O‖ ≤ 1 → ‖braket ψ (O *ᵥ ψ) - braket φ (O *ᵥ φ)‖ ≤
      2 * ‖O‖ * ‖(toLp 2 ((1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ) : EuclideanSpace ℂ (Config n))‖ ∧
        2 * ‖O‖ * ‖(toLp 2 ((1 - ((F.rot γ ω).U I)ᴴ) *ᵥ ψ) : EuclideanSpace ℂ (Config n))‖ ≤ 2 * ‖(F.rot γ ω).U I - 1‖ := by
    intro O hO
    refine ⟨?_, ?_⟩
    · rw [← e]; exact norm_expectation_rot_sub_le hψ1 hφ1 O
    · refine mul_le_mul (by linarith) hN (norm_nonneg _) zero_le_two
  refine ⟨?_, ?_, ?_⟩
  · rintro O (rfl | rfl | rfl)
    · exact key _ hA
    · exact key _ hB
    · exact key _ hAB
  · have h1 := (key A hA).1.trans (key A hA).2
    have h2 := (key B hB).1.trans (key B hB).2
    have h3 := (norm_braket_le_of_unit hψ1 A).trans hA
    have h4 := (norm_braket_le_of_unit hφ1 B).trans hB
    have e1 : braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ) - braket φ (A *ᵥ φ) * braket φ (B *ᵥ φ) =
        braket ψ (A *ᵥ ψ) * (braket ψ (B *ᵥ ψ) - braket φ (B *ᵥ φ)) +
          (braket ψ (A *ᵥ ψ) - braket φ (A *ᵥ φ)) * braket φ (B *ᵥ φ) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h5 := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
    have h6 := mul_le_mul h1 h4 (norm_nonneg _) (by positivity)
    linarith
  · have h1 := norm_cov_sub_cov_le hψ1 hφ1 hA hB
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hN (by norm_num))

/-- Lines 1133-1142, the conclusion for the word that meets both supports: if `K` separates the supports of the contractions `A`, `B` and `σ` has a word on
`I ⊇ K`, then `Cov_{U_I†ψ}(A,B) = 0`, hence `|Cov_ψ(A,B)| ≤ 6‖U_I - 1‖`, for `ψ = U|σ⟩`. -/
theorem WordFamily.rot_cov_chain (γ : ℝ) (ω : Disorder n) {σ : Config n} {I K : Interval n} {S T : Finset (Fin n)} {A B : Op n}
    (hK : OppositeSides K S T) (hAS : SupportedIn S A) (hBT : SupportedIn T B) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hI : (F.rot γ ω).occ I σ) (hKI : K.sites ⊆ I.sites) {ψ : Config n → ℂ} (hψ : ψ = (F.rot γ ω).total *ᵥ ket σ) :
    cov (((F.rot γ ω).U I)ᴴ *ᵥ ψ) A B = 0 ∧ ‖cov ψ A B‖ ≤ 6 * ‖(F.rot γ ω).U I - 1‖ := by
  have h0 : cov (((F.rot γ ω).U I)ᴴ *ᵥ ψ) A B = 0 := by
    rw [hψ]; exact (F.rot γ ω).cov_undo_eq_zero hK hAS hBT hI hKI
  have h1 := (F.rot_expectation_chain γ ω σ I hA hB hψ rfl).2.2
  rw [h0, sub_zero] at h1
  exact ⟨h0, h1⟩

/-- The second relation of line 1665, for every `b₀ ≥ c|log γ| A^α` and `log n ≥ 1`: `e^{-b₀(log n)²} ≤ γ^{c L^α}`, `L = ⌊A (log n)^{2/α}⌋`. -/
theorem exp_neg_le_rpow_floor {c α a b₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    (hab : c * |Real.log γ| * a ^ α ≤ b₀) {n : ℕ} (hn : 1 ≤ Real.log n) :
    Real.exp (-(b₀ * Real.log n ^ 2)) ≤ γ ^ (c * (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) ^ α) := by
  have hG : 0 < Real.log n ^ (2 / α) := Real.rpow_pos_of_pos (by linarith) _
  have hLg : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le hγ1)
  set L := ⌊a * Real.log n ^ (2 / α)⌋₊
  have h6 : (L : ℝ) ^ α ≤ a ^ α * Real.log n ^ 2 := by
    calc (L : ℝ) ^ α ≤ (a * Real.log n ^ (2 / α)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hα0.le
      _ = _ := by rw [Real.mul_rpow ha.le hG.le, (log_le_rpow_log hα0 hα1 hn).2.2]
  rw [Real.rpow_def_of_pos hγ]
  refine Real.exp_le_exp.2 ?_
  have h7 : c * |Real.log γ| * (L : ℝ) ^ α ≤ b₀ * Real.log n ^ 2 := by
    calc _ ≤ c * |Real.log γ| * (a ^ α * Real.log n ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = c * |Real.log γ| * a ^ α * Real.log n ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
  have h8 : c * |Real.log γ| * (L : ℝ) ^ α = -(Real.log γ * (c * (L : ℝ) ^ α)) := by rw [hLg]; ring
  linarith

/-- The display of line 1665 with its three members, for the event `E_n^-` of the remark, with `b₀ = |log γ|`, `0 < c|log γ| A^α < b₀` and
`L = ⌊A (log n)^{2/α}⌋`: for large `n`, `P(E_n^-) ≤ e^{-b₀(log n)²} ≤ γ^{c L^α}`. -/
theorem conditioning_prob_chain (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ b₀ : ℝ, b₀ = |Real.log γ| ∧ 0 < b₀ ∧ ∀ c α a : ℝ, 0 < c → 0 < α → α < 1 → 0 < a → c * |Real.log γ| * a ^ α < b₀ →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (disorderMeasure n).real (leftWordEvent γ n) ≤ Real.exp (-(b₀ * Real.log n ^ 2)) ∧
          Real.exp (-(b₀ * Real.log n ^ 2)) ≤ γ ^ (c * (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) ^ α) := by
  obtain ⟨_, n₁, hn₁⟩ := exists_obstruction_threshold one_pos
  refine ⟨_, rfl, abs_log_pos hγ (by linarith), fun c α a hc hα0 hα1 ha hab => ⟨max n₁ 129, fun n hn => ⟨?_, ?_⟩⟩⟩
  · have hr := (hn₁ n (le_of_max_le_left hn)).1
    exact (prob_leftWordEvent_le hγ hγ8 hr).trans (two_mul_fieldWindow_pow_le hγ hγ8 (le_of_max_le_right hn) hr)
  · refine exp_neg_le_rpow_floor hγ (by linarith) hc hα0 hα1 ha hab.le ?_
    have h1 : 129 ≤ n := le_of_max_le_right hn
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]

end SpinCorrelations
