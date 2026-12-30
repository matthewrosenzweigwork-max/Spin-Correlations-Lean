module

public import SpinCorrelations.Lib.Rot.LocalBound
public import SpinCorrelations.Lib.Rot.CovRot

/-! Complete forms of three steps of Section 3 for a system of rotations: the size of `Δ_I`, the weighted sum with the printed
product and exponential series, and the tensor factorization of `U|σ⟩`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {γ : ℝ}

namespace RotationSystem

variable (R : RotationSystem n)

theorem norm_adj_sub_one (I : Interval n) : ‖R.adj.U I - 1‖ = ‖R.U I - 1‖ := by
  have e : R.adj.U I - 1 = (R.U I - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one]; rfl
  rw [e, l2_opNorm_conjTranspose]

/-- Lines 1077-1080: `‖Δ_I‖ ≤ 2 ‖U_I - 1‖ ≤ 6 γ^{|I|/3}` in both directions of the conjugation. The premise is
(3.8), lines 1001-1005, for the interval `I`. -/
theorem norm_delta_le_rpow {I : Interval n} (hgood : ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) (O : Op n) :
    (‖R.delta I O‖ ≤ 2 * ‖R.U I - 1‖ * ‖O‖ ∧ ‖R.adj.delta I O‖ ≤ 2 * ‖R.U I - 1‖ * ‖O‖) ∧
      2 * ‖R.U I - 1‖ * ‖O‖ ≤ 6 * γ ^ ((I.len : ℝ) / 3) * ‖O‖ := by
  refine ⟨⟨R.norm_delta_le I O, ?_⟩, ?_⟩
  · have := R.adj.norm_delta_le I O
    rwa [R.norm_adj_sub_one] at this
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

open Classical in
/-- The exponent of lines 1101-1110: at most `2 k_m` intervals of length `k_m` meet but do not contain `S`, so the factors
`6 γ^{|I|/6}` sum to at most `12 ∑_m k_m γ^{k_m/6}`. -/
theorem sum_goodFactor_le_tsum (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (S : Interval n) (bad : Finset (Interval n)) :
    ∑ I ∈ outerSet S bad, goodFactor γ I ≤
      12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6) := by
  have hs := (tsum_wordLen_le hγ hγ8).1
  have hf (s : Finset ℕ) (h8 : ∀ m ∈ s, 8 ≤ m) : ∑ m ∈ s, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) ≤
      ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6) := by
    have : s = (s.image fun m => m - 8).image fun j => j + 8 := by
      rw [Finset.image_image]
      conv_lhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun m hm => (Nat.sub_add_cancel (h8 m hm)).symm
    rw [this, Finset.sum_image fun a _ b _ h => by simpa using h]
    exact hs.sum_le_tsum _ fun _ _ => by positivity
  have hx (x : Fin n) : ∑ I : Interval n with x ∈ I.sites ∧ I.IsWordLength, goodFactor γ I ≤
      6 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6) := by
    calc _ = 6 * ∑ I : Interval n with x ∈ I.sites ∧ I.IsWordLength, γ ^ ((I.len : ℝ) / 6) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [goodFactor, ite_eq_left (Finset.mem_filter.1 hI).2.2]
      _ ≤ 6 * ∑ m ∈ (Finset.Icc 8 n).filter (fun m => 0 ≤ wordLen m),
            (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sum_word_intervals_le x Interval.IsWordLength (f := fun j => γ ^ ((j : ℝ) / 6))
            (fun _ => by positivity) (d := 0) fun I hI => ⟨hI, Nat.zero_le _⟩
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (hf _ fun m hm => (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1) (by norm_num)
  calc _ = ∑ I ∈ (outerSet S bad).filter fun I => I.IsWordLength, goodFactor γ I := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases h : I.IsWordLength <;> simp [goodFactor, h]
    _ ≤ ∑ I ∈ (Finset.univ.filter fun I : Interval n => S.first ∈ I.sites ∧ I.IsWordLength) ∪
          Finset.univ.filter fun I : Interval n => S.last ∈ I.sites ∧ I.IsWordLength, goodFactor γ I := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ => goodFactor_nonneg hγ I
        intro I hI
        simp only [outerSet, Finset.mem_filter, Finset.mem_univ, true_and,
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

theorem weighted_sum_part_le_prod (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) {bad : Finset (Interval n)} {𝓡 : Finset (Fin n)} (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡)
    (hgood : ∀ I ∉ bad, I.IsWordLength → ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    ∑ J : Interval n with S.sites ⊆ J.sites,
      γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.part S bad O J‖ ≤
      (∏ I ∈ outerSet S bad, (1 + goodFactor γ I)) * ‖O‖ := by
  calc _ ≤ ∑ J : Interval n with S.sites ⊆ J.sites,
        ∑ A ∈ (outerSet S bad).powerset with hullInterval S bad A = J, (∏ I ∈ A, goodFactor γ I) * ‖O‖ := by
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
    _ = _ := by rw [Finset.prod_one_add, Finset.sum_mul]

/-- Lines 1101-1112: the weighted sum of the larger of the two norms is at most
`2 ‖O‖ ∏_{I ∈ 𝒢} (1 + 6 γ^{|I|/6}) ≤ 2 ‖O‖ exp(12 ∑_{m ≥ 8} k_m γ^{k_m/6})`; the factor of an interval that is not a word
interval is `1`. The premise on the good intervals is (3.8), lines 1001-1005. -/
theorem weighted_sum_max_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) {bad : Finset (Interval n)} {𝓡 : Finset (Fin n)} (h𝓡 : ∀ I ∈ bad, I.sites ⊆ 𝓡)
    (hgood : ∀ I ∉ bad, I.IsWordLength → ‖R.U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3)) :
    ∑ J : Interval n with S.sites ⊆ J.sites, γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) *
        max ‖R.adj.part S bad O J‖ ‖R.part S bad O J‖ ≤ 2 * ‖O‖ * ∏ I ∈ outerSet S bad, (1 + goodFactor γ I) ∧
      2 * ‖O‖ * ∏ I ∈ outerSet S bad, (1 + goodFactor γ I) ≤ 2 * ‖O‖ *
        Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) := by
  have h1 := R.adj.weighted_sum_part_le_prod hγ hγ8 hO h𝓡 fun I hI h => by
    rw [R.norm_adj_sub_one]; exact hgood I hI h
  have h2 := R.weighted_sum_part_le_prod hγ hγ8 hO h𝓡 hgood
  constructor
  · calc _ ≤ ∑ J : Interval n with S.sites ⊆ J.sites,
          (γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.adj.part S bad O J‖ +
            γ ^ (-(1 / 6 * (uncovered 𝓡 (J.sites \ S.sites) : ℝ))) * ‖R.part S bad O J‖) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          linarith
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.prod_one_add_le_exp_sum _ fun I => goodFactor_nonneg hγ I).trans ?_
    exact Real.exp_le_exp.2 (sum_goodFactor_le_tsum hγ hγ8 S bad)

/-- The factorization for a set of pairwise disjoint intervals: the coefficient of `|τ⟩` in `∏_{I ∈ s} U_I|σ⟩` is `0` unless `τ = σ` off
the intervals, and then the product of the coefficients of `U_I|σ⟩` at the spins of `τ` in `I`. -/
theorem prodOn_mulVec_ket_apply (s : Finset (Interval n)) (σ : Config n)
    (hs : ∀ I ∈ s, ∀ J ∈ s, I ≠ J → Disjoint I.sites J.sites) (τ : Config n) :
    (R.prodOn s *ᵥ ket σ) τ = (if ∀ x, (∀ I ∈ s, x ∉ I.sites) → τ x = σ x then 1 else 0) *
      ∏ I ∈ s, R.U I (fun x => if x ∈ I.sites then τ x else σ x) σ := by
  classical
  induction s using Finset.induction_on generalizing τ with
  | empty =>
    rw [prodOn_empty, one_mulVec, ket, Pi.single_apply]
    simp [funext_iff]
  | insert I s hI ih =>
    have hs' : ∀ J ∈ s, ∀ K ∈ s, J ≠ K → Disjoint J.sites K.sites := fun J hJ K hK =>
      hs J (Finset.mem_insert_of_mem hJ) K (Finset.mem_insert_of_mem hK)
    have hd : ∀ J ∈ s, Disjoint I.sites J.sites := fun J hJ =>
      hs I (Finset.mem_insert_self _ _) J (Finset.mem_insert_of_mem hJ) fun h => hI (h ▸ hJ)
    set ρ : Config n := fun x => if x ∈ I.sites then σ x else τ x with hρ
    rw [R.prodOn_insert hI, ← mulVec_mulVec, mulVec, dotProduct, Finset.sum_eq_single ρ]
    · have h1 : R.U I τ ρ = R.U I (fun x => if x ∈ I.sites then τ x else σ x) σ :=
        (R.supported I).apply_congr (fun x hx => by simp [hρ, hx]) (fun x hx => by simp [hx])
          (fun x hx => by simp [hx]) (fun x hx => by simp [hρ, hx])
      have h2 : ∀ J ∈ s, (fun x => if x ∈ J.sites then ρ x else σ x) = fun x => if x ∈ J.sites then τ x else σ x := by
        intro J hJ
        funext x
        by_cases hx : x ∈ J.sites
        · simp [hx, hρ, Finset.disjoint_right.1 (hd J hJ) hx]
        · simp [hx]
      have h3 : (∀ x, (∀ J ∈ s, x ∉ J.sites) → ρ x = σ x) ↔ ∀ x, (∀ J ∈ insert I s, x ∉ J.sites) → τ x = σ x := by
        refine forall_congr' fun x => ?_
        rw [Finset.forall_mem_insert]
        by_cases hx : x ∈ I.sites <;> simp [hρ, hx]
      rw [ih hs' ρ, h1, Finset.prod_insert hI, Finset.prod_congr rfl fun J hJ => by rw [h2 J hJ]]
      simp only [h3]
      ring
    · intro ρ' _ hne
      by_cases h : ∀ x, x ∉ I.sites → τ x = ρ' x
      · rw [ih hs' ρ', ite_eq_right, zero_mul, mul_zero]
        intro h'
        refine hne (funext fun x => ?_)
        by_cases hx : x ∈ I.sites
        · simp only [hρ, hx, if_true]
          exact h' x fun J hJ hxJ => Finset.disjoint_left.1 (hd J hJ) hx hxJ
        · simp only [hρ, hx, if_false]
          exact (h x hx).symm
      · push_neg at h
        obtain ⟨x, hx, hx'⟩ := h
        rw [(R.supported I).apply_eq_zero hx hx', zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

open Classical in
/-- Lines 1127-1130: the words of `σ` are pairwise disjoint; `U|σ⟩` is the tensor product of the vectors `U_I|σ_I⟩` over the
words `I` of `σ` and of the spins `σ_x` at the other sites (written in coordinates); and if no word of `σ` meets both supports, the
covariance of `A` and `B` in `U|σ⟩` is `0`. -/
theorem total_mulVec_ket_factorizes (σ : Config n) :
    (∀ I J, R.occ I σ → R.occ J σ → I ≠ J → Disjoint I.sites J.sites) ∧
      (∀ τ, (R.total *ᵥ ket σ) τ = (if ∀ x, (∀ I, R.occ I σ → x ∉ I.sites) → τ x = σ x then 1 else 0) *
        ∏ I : Interval n with R.occ I σ, R.U I (fun x => if x ∈ I.sites then τ x else σ x) σ) ∧
      ∀ (S T : Finset (Fin n)) (A B : Op n), Disjoint S T → SupportedIn S A → SupportedIn T B →
        (∀ I, R.occ I σ → Disjoint I.sites S ∨ Disjoint I.sites T) → cov (R.total *ᵥ ket σ) A B = 0 := by
  refine ⟨R.occ_disjoint σ, fun τ => ?_, fun S T A B hST hA hB h =>
    R.cov_prodOn_eq_zero hST hA hB _ σ fun I _ hI => h I hI⟩
  rw [total, R.prodOn_mulVec_ket, R.prodOn_mulVec_ket_apply _ σ fun I hI J hJ =>
    R.occ_disjoint σ I J (Finset.mem_filter.1 hI).2 (Finset.mem_filter.1 hJ).2]
  simp

end RotationSystem

end SpinCorrelations
