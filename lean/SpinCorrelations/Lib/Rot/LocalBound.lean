module

public import SpinCorrelations.Lib.Rot.Local
public import SpinCorrelations.Definitions

/-! The weighted sum of the locality estimate, (3.21), for one realization. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ}

/-- `γ^{-c x}` for the weights. -/
theorem rpow_neg_le_prod (hγ : 0 < γ) (hγ1 : γ ≤ 1) {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    {A : Finset (Interval n)} (h : k ≤ ∑ I ∈ A, I.len) :
    γ ^ (-(c * (k : ℝ))) ≤ ∏ I ∈ A, γ ^ (-(c * (I.len : ℝ))) := by
  rw [← Real.rpow_sum_of_pos hγ, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc))
  exact_mod_cast h

/-- The factor `6 γ^{|I|/6}` of an interval in `𝒢`; it is `0` if `I` has not the length of a word. -/
noncomputable def goodFactor (γ : ℝ) (I : Interval n) : ℝ :=
  open Classical in if I.IsWordLength then 6 * γ ^ ((I.len : ℝ) / 6) else 0

theorem goodFactor_nonneg (hγ : 0 < γ) (I : Interval n) : 0 ≤ goodFactor γ I := by
  unfold goodFactor; split_ifs <;> positivity

/-- At most `2 j` intervals of length `j` cross an endpoint of `S`, lines 1101-1102, so the sum of the factors over `𝒢`
is at most `12 ∑_m k_m γ^{k_m/6} ≤ 3.6·10⁻⁴`. -/
theorem sum_goodFactor_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (S : Interval n)
    (bad : Finset (Interval n)) :
    ∑ I ∈ RotationSystem.outerSet S bad, goodFactor γ I ≤ 12 * (3 * (10 : ℝ)⁻¹ ^ 5) := by
  classical
  have hx (x : Fin n) : ∑ I : Interval n with x ∈ I.sites ∧ I.IsWordLength, goodFactor γ I ≤
      6 * (3 * (10 : ℝ)⁻¹ ^ 5) := by
    calc _ = 6 * ∑ I : Interval n with x ∈ I.sites ∧ I.IsWordLength, γ ^ ((I.len : ℝ) / 6) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [goodFactor, ite_eq_left (Finset.mem_filter.1 hI).2.2]
      _ ≤ 6 * ∑ m ∈ (Finset.Icc 8 n).filter (fun m => 0 ≤ wordLen m),
            (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sum_word_intervals_le x Interval.IsWordLength (f := fun j => γ ^ ((j : ℝ) / 6))
            (fun _ => by positivity) (d := 0) fun I hI => ⟨hI, Nat.zero_le _⟩
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_wordLen_le hγ hγ8 fun m hm => ?_) (by norm_num)
          exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
  calc _ ≤ ∑ I ∈ (Finset.univ.filter fun I : Interval n => S.first ∈ I.sites ∧ I.IsWordLength) ∪
          Finset.univ.filter fun I : Interval n => S.last ∈ I.sites ∧ I.IsWordLength,
            goodFactor γ I := by
        have h1 : ∑ I ∈ RotationSystem.outerSet S bad, goodFactor γ I =
            ∑ I ∈ (RotationSystem.outerSet S bad).filter fun I => I.IsWordLength,
              goodFactor γ I := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases h : I.IsWordLength <;> simp [goodFactor, h]
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ => goodFactor_nonneg hγ I
        intro I hI
        simp only [RotationSystem.outerSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Interval.not_disjoint_iff, Interval.sites_subset, not_or] at hI
        have hS : (S.first : ℕ) ≤ S.last := S.le
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Interval.mem_sites, hI.2, and_true]
        omega
    _ ≤ ∑ I : Interval n with S.first ∈ I.sites ∧ I.IsWordLength, goodFactor γ I +
          ∑ I : Interval n with S.last ∈ I.sites ∧ I.IsWordLength, goodFactor γ I := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun I _ => goodFactor_nonneg hγ I)
    _ ≤ _ := by linarith [hx S.first, hx S.last]

namespace RotationSystem

variable (R : RotationSystem n)

/-- Lines 1088-1094: for `c = 1/6` the weight times the norm of the term with index `𝒜` is at most
`‖O‖ ∏_{I ∈ 𝒜} 6 γ^{|I|/6}`. The premise on the good intervals is (3.8), lines 1001-1005. -/
theorem weight_mul_norm_term_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) {bad A : Finset (Interval n)} (hA : A ⊆ outerSet S bad)
    {𝓡 : Finset (Fin n)} (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡)
    (hgood : ∀ I ∉ bad, I.IsWordLength → ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    γ ^ (-(1 / 6 * (uncovered 𝓡 ((hullInterval S bad A).sites \ S.sites) : ℝ))) *
      ‖R.term S bad O A‖ ≤ (∏ I ∈ A, goodFactor γ I) * ‖O‖ := by
  classical
  set b : Interval n → ℝ := fun I => if I.IsWordLength then 6 * γ ^ ((I.len : ℝ) / 3) else 0
  have hb : ∀ I ∈ A, 2 * ‖R.U I - 1‖ ≤ b I := by
    intro I hI
    by_cases h : I.IsWordLength
    · simp only [b, h, ite_true]
      have := hgood I (fun hh => (Finset.mem_filter.1 (hA hI)).2.2 (Or.inr hh)) h
      linarith
    · simp [b, h, R.trivial I h]
  have h1 := R.norm_deltaOn_le hb
    ((R.prodOn (innerSet S bad))ᴴ * O * R.prodOn (innerSet S bad))
  rw [(R.conj_innerSet hO bad).1] at h1
  have h2 := rpow_neg_le_prod hγ (hγ8.trans (by norm_num)) (c := 1 / 6) (by norm_num)
    (R.term_supported hO hA h𝓡).2
  have hb0 : ∀ I ∈ A, 0 ≤ b I := fun I hI => le_trans (by positivity) (hb I hI)
  calc _ ≤ (∏ I ∈ A, γ ^ (-(1 / 6 * (I.len : ℝ)))) * ((∏ I ∈ A, b I) * ‖O‖) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
    _ = _ := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun I _ => ?_
        by_cases h : I.IsWordLength
        · simp only [b, goodFactor, h, ite_true]
          rw [mul_left_comm, ← Real.rpow_add hγ]
          congr 2; ring
        · simp [b, goodFactor, h]

/-- One family of the locality estimate, lines 1101-1112: `∑_J γ^{-c|(J \ S) \ 𝓡|} ‖O_J‖ ≤ ‖O‖ exp(12 ∑_m …)`. -/
theorem weighted_sum_part_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) {bad : Finset (Interval n)}
    {𝓡 : Finset (Fin n)} (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡)
    (hgood : ∀ I ∉ bad, I.IsWordLength → ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    ∑ J : Interval n with S.sites ⊆ J.sites,
      γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.part S bad O J‖ ≤
      Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) * ‖O‖ := by
  calc _ ≤ ∑ J : Interval n with S.sites ⊆ J.sites,
        ∑ A ∈ (outerSet S bad).powerset with hullInterval S bad A = J,
          (∏ I ∈ A, goodFactor γ I) * ‖O‖ := by
        refine Finset.sum_le_sum fun J _ => ?_
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun A hA => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hA
        have := R.weight_mul_norm_term_le hγ hγ8 hO hA.1 h𝓡 hgood
        rwa [hA.2] at this
    _ = ∑ A ∈ (outerSet S bad).powerset, (∏ I ∈ A, goodFactor γ I) * ‖O‖ := by
        refine Finset.sum_fiberwise_of_maps_to (fun A hA => ?_) _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, subset_hull (Finset.mem_powerset.1 hA)⟩
    _ = (∏ I ∈ outerSet S bad, (1 + goodFactor γ I)) * ‖O‖ := by
        rw [Finset.prod_one_add, Finset.sum_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (Real.prod_one_add_le_exp_sum _ fun I => goodFactor_nonneg hγ I).trans ?_
        exact Real.exp_le_exp.2 (sum_goodFactor_le hγ hγ8 S bad)

/-- Lines 1101-1119, (3.21): for `c = 1/6` the weighted sum over both families is at most
`2 ‖O‖ exp(12 ∑_m k_m γ^{k_m/6}) ≤ 2.001 ‖O‖`. Together with the expansions this is `IsLocalDecomposition`. -/
theorem isLocalDecomposition (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) {bad : Finset (Interval n)}
    {𝓡 : Finset (Fin n)} (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡)
    (hgood : ∀ I ∉ bad, I.IsWordLength → ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    IsLocalDecomposition γ (1 / 6) 2.001 𝓡 R.total S O (R.adj.part S bad O) (R.part S bad O) where
  supported₁ J _ := R.adj.part_supported hO bad J
  supported₂ J _ := R.part_supported hO bad J
  sum₁ := by
    have := R.adj.conj_total_eq_sum_part hO bad
    rwa [total, adj_prodOn, conjTranspose_conjTranspose] at this
  sum₂ := R.conj_total_eq_sum_part hO bad
  weighted_le := by
    have hgood' : ∀ I ∉ bad, I.IsWordLength → ‖R.adj.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3) := by
      intro I hI h
      have e : R.adj.U I - 1 = (R.U I - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one]; rfl
      rw [e, l2_opNorm_conjTranspose]
      exact hgood I hI h
    have h1 := R.adj.weighted_sum_part_le hγ hγ8 hO h𝓡 hgood'
    have h2 := R.weighted_sum_part_le hγ hγ8 hO h𝓡 hgood
    have h3 : Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) ≤ 1.0005 := by
      refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
      norm_num
    calc _ ≤ ∑ J : Interval n with S.sites ⊆ J.sites,
          (γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.adj.part S bad O J‖ +
            γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.part S bad O J‖) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          have := mul_le_mul_of_nonneg_right h3 (norm_nonneg O)
          linarith

end RotationSystem

end SpinCorrelations
