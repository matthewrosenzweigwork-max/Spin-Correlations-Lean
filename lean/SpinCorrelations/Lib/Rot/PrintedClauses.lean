module

public import SpinCorrelations.Lib.Rot.MainObstruction
public import SpinCorrelations.Lib.Rot.Instance
public import SpinCorrelations.Lib.Rot.SureCover
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! Printed clauses and members of displays that were used inside proofs but stood in no statement. No theorem uses this file. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator ENNReal

/-! ### The sure cover, lines 396-404 -/

/-- Part of lines 396-407: the probabilities of the events, lines 398-401: `P(B_{x}) = u`, `P(B_{[x,x+1]}) = 1 - u²`, and all other events are
empty. -/
theorem prob_sureCoverEvent {n : ℕ} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (I : Interval n) :
    (I.len = 1 → (disorderMeasure n).real (sureCoverEvent u I) = u) ∧
      (I.len = 2 → (disorderMeasure n).real (sureCoverEvent u I) = 1 - u ^ 2) ∧
      (I.len ≠ 1 → I.len ≠ 2 → sureCoverEvent u I = ∅) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
  · have e : sureCoverEvent (n := n) u I = {ω | field ω I.first < u} := by
      ext ω; simp [sureCoverEvent, h1]
    rw [e, measureReal_def, prob_field_lt u1, ENNReal.toReal_ofReal u0]
  · have hne : I.first ≠ I.last := by
      intro h
      have := I.last_eq
      rw [← h] at this; omega
    have e : sureCoverEvent (n := n) u I = ({ω | field ω I.first < u} ∩ {ω | field ω I.last < u})ᶜ := by
      ext ω
      simp only [sureCoverEvent, h2, Set.mem_ofPred_eq, le_max_iff, Set.mem_compl_iff,
        Set.mem_inter_iff, not_and_or, not_lt]
      simp
    have hm (x : Fin n) : MeasurableSet {ω : Disorder n | field ω x < u} :=
      disorderSigma_le Finset.univ _ (measurableSet_field_lt (Finset.mem_univ x) u)
    have hind : disorderMeasure n ({ω | field ω I.first < u} ∩ {ω | field ω I.last < u}) =
        ENNReal.ofReal u * ENNReal.ofReal u := by
      have h := (iIndepFun_disorder n).indepFun
        (show (Sum.inl I.first : Fin n ⊕ Interval n) ≠ Sum.inl I.last by simpa using hne)
      have h' := h.measure_inter_preimage_eq_mul (Set.Iio u) (Set.Iio u)
        measurableSet_Iio measurableSet_Iio
      exact h'.trans (congrArg₂ (· * ·) (prob_field_lt u1 I.first) (prob_field_lt u1 I.last))
    rw [e, probReal_compl_eq_one_sub ((hm _).inter (hm _)), measureReal_def, hind,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal u0, sq]
  · ext ω; simp [sureCoverEvent, h1, h2]

/-- Lines 398-404, with every printed member: for `u = γ^c ≥ 2^{-1/2}` one has `P(B_{x}) = u`, `P(B_{[x,x+1]}) = 1 - u²`, the
other events are empty, and `1 - u² ≤ u² ≤ u^{2^α}` with `u^{2^α} = γ^{c 2^α}`; so (1.8) holds. -/
theorem sureCoverEvent_printed {n : ℕ} {γ c α : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c) (hα1 : α < 1) :
    (∀ I : Interval n, (I.len = 1 → (disorderMeasure n).real (sureCoverEvent (γ ^ c) I) = γ ^ c) ∧
      (I.len = 2 → (disorderMeasure n).real (sureCoverEvent (γ ^ c) I) = 1 - (γ ^ c) ^ 2) ∧
      (I.len ≠ 1 → I.len ≠ 2 → sureCoverEvent (γ ^ c) I = ∅)) ∧
    1 - (γ ^ c) ^ 2 ≤ (γ ^ c) ^ 2 ∧ (γ ^ c) ^ 2 ≤ (γ ^ c) ^ ((2 : ℝ) ^ α) ∧
    (γ ^ c) ^ ((2 : ℝ) ^ α) = γ ^ (c * (2 : ℝ) ^ α) ∧
    CoverCondition γ α c (sureCoverEvent (n := n) (γ ^ c)) := by
  have u0 : 0 < γ ^ c := Real.rpow_pos_of_pos hγ c
  have u1 : γ ^ c ≤ 1 := Real.rpow_le_one hγ.le hγ1.le hc.le
  have hu2 : 1 / 2 ≤ (γ ^ c) ^ 2 := by
    calc (1 / 2 : ℝ) = (√2)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      _ ≤ (γ ^ c) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  refine ⟨prob_sureCoverEvent u0.le u1, by linarith, ?_, (Real.rpow_mul hγ.le _ _).symm,
    coverCondition_sureCoverEvent hγ hγ1 hc hu hα1⟩
  rw [← Real.rpow_two]
  refine Real.rpow_le_rpow_of_exponent_ge u0 u1 ?_
  calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
    _ = 2 := Real.rpow_one 2

/-! ### The diagonal operator of a component, lines 1040-1047 -/

section Diagonal

variable {n : ℕ} (F : WordFamily) {γ : ℝ}

/-- Lines 1043-1047, for the operator `D_B = ∑_{x ∈ B} h_x Z_x + ∑_{I ⊆ B} F_I` of the chain, `F_I` the diagonal terms after the
rotation: `‖D_B‖ ≤ ∑_{x ∈ B} h_x + ∑_{j=1}^{|B|} (|B|-j+1) γ^j ≤ |B| + ∑_{j=1}^{|B|} (|B|-j+1) γ^j ≤ |B|/(1-γ)`. It holds for every interval
`B`, so for the components of `𝓡`. -/
theorem WordFamily.norm_componentPart_le (hγ : 0 < γ) (hγ1 : γ < 1) (ω : Disorder n) (B : Interval n) :
    ‖∑ x ∈ B.sites, (field ω x : ℂ) • (pauliZ x : Op n) +
        ∑ I : Interval n with I.sites ⊆ B.sites, F.diagPart wordRotation γ I ω‖ ≤
      ∑ x ∈ B.sites, field ω x + ∑ j ∈ Finset.Icc 1 B.len, ((B.len : ℝ) - j + 1) * γ ^ j ∧
    ∑ x ∈ B.sites, field ω x + ∑ j ∈ Finset.Icc 1 B.len, ((B.len : ℝ) - j + 1) * γ ^ j ≤
      (B.len : ℝ) + ∑ j ∈ Finset.Icc 1 B.len, ((B.len : ℝ) - j + 1) * γ ^ j ∧
    (B.len : ℝ) + ∑ j ∈ Finset.Icc 1 B.len, ((B.len : ℝ) - j + 1) * γ ^ j ≤ B.len / (1 - γ) := by
  have e : ∑ I : Interval n with I.sites ⊆ B.sites, γ ^ I.len =
      ∑ j ∈ Finset.Icc 1 B.len, ((B.len : ℝ) - j + 1) * γ ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Interval.len) (t := Finset.Icc 1 B.len)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_congr rfl (g := fun _ => γ ^ j) (by simp +contextual), Finset.sum_const, nsmul_eq_mul]
      have := card_intervals_subset B hj.1 hj.2
      rw [Finset.filter_filter]
      simp only [and_comm (b := Interval.len _ = j)]
      rw [this]
      push_cast [Nat.cast_sub hj.2]
      ring
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Interval.sites_subset] at hI
      have := I.last_eq; have := B.last_eq; have := I.len_pos
      rw [Finset.mem_Icc]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun x _ => ?_)
      (norm_sum_le_of_le _ fun I _ => (F.diagPart_properties wordRotation hγ.le I ω).2.2.2))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (field_mem ω x).1]
    exact mul_le_of_le_one_right (field_mem ω x).1 (norm_pauliZ_rot_le x)
  · refine add_le_add_left ?_ _
    refine (Finset.sum_le_sum fun x _ => (field_mem ω x).2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h : (B.first : ℕ) ≤ B.last := B.le
    simp only [Interval.sites, Fin.card_Icc, Interval.len]
    congr 1; omega
  · rw [← e, div_eq_inv_mul]
    exact sum_subset_pow_le hγ hγ1 B

end Diagonal

/-! ### The locality sum, lines 1096-1120 -/

section LocalSum

variable {n : ℕ}

/-- The count of lines 1101-1102: at most `2j` intervals of length `j` contain an endpoint of `S`; an interval that meets `S` and
is not contained in `S` is one of them, and of these there are at most `2(j-1)`. -/
theorem card_crossing_le (S : Interval n) (j : ℕ) :
    (Finset.univ.filter fun I : Interval n => I.len = j ∧ (S.first ∈ I.sites ∨ S.last ∈ I.sites)).card ≤ 2 * j ∧
      (∀ I : Interval n, ¬Disjoint I.sites S.sites → ¬I.sites ⊆ S.sites → S.first ∈ I.sites ∨ S.last ∈ I.sites) ∧
      (Finset.univ.filter fun I : Interval n => I.len = j ∧ ¬Disjoint I.sites S.sites ∧ ¬I.sites ⊆ S.sites).card ≤
        2 * (j - 1) := by
  classical
  have hS : (S.first : ℕ) ≤ S.last := S.le
  refine ⟨?_, fun I h1 h2 => ?_, ?_⟩
  · calc _ ≤ ((Finset.univ.filter fun I : Interval n => I.len = j ∧ S.first ∈ I.sites) ∪
          Finset.univ.filter fun I : Interval n => I.len = j ∧ S.last ∈ I.sites).card := by
          refine Finset.card_le_card fun I hI => ?_
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
          tauto
      _ ≤ _ := (Finset.card_union_le _ _).trans
          (by linarith [card_intervals_mem_le S.first j, card_intervals_mem_le S.last j])
  · rw [Interval.not_disjoint_iff] at h1
    rw [Interval.sites_subset] at h2
    simp only [Interval.mem_sites]
    omega
  · have key (p q : ℕ) (P : Interval n → Prop) [DecidablePred P] (hP : ∀ I, P I → I.len = j ∧ p < (I.first : ℕ) + j ∧ (I.first : ℕ) + j < q)
        (hq : q = p + j) : (Finset.univ.filter P).card ≤ j - 1 := by
      calc _ ≤ (Finset.Ioo p q).card := by
            refine Finset.card_le_card_of_injOn (fun I => (I.first : ℕ) + j) ?_ ?_
            · intro I hI
              have := hP I (Finset.mem_filter.1 hI).2
              simp only [Finset.coe_Ioo, Set.mem_Ioo]
              omega
            · intro I hI J hJ h
              have h1 := hP I (Finset.mem_filter.1 hI).2
              have h2 := hP J (Finset.mem_filter.1 hJ).2
              exact Interval.ext_first_len (by simpa using h) (h1.1.trans h2.1.symm)
        _ = j - 1 := by rw [Nat.card_Ioo]; omega
    calc _ ≤ ((Finset.univ.filter fun I : Interval n => I.len = j ∧ (I.first : ℕ) < S.first ∧ (S.first : ℕ) ≤ I.last) ∪
          Finset.univ.filter fun I : Interval n => I.len = j ∧ (I.first : ℕ) ≤ S.last ∧ (S.last : ℕ) < I.last).card := by
          refine Finset.card_le_card fun I hI => ?_
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Interval.not_disjoint_iff,
            Interval.sites_subset] at hI ⊢
          omega
      _ ≤ (j - 1) + (j - 1) := by
          refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
          · refine key S.first (S.first + j) _ (fun I hI => ?_) rfl
            have := I.last_eq
            omega
          · refine key (S.last + 1) (S.last + 1 + j) _ (fun I hI => ?_) rfl
            have := I.last_eq
            omega
      _ = _ := by omega

/-- Lines 1118-1119: the right side of (3.21) is at most `2.001 ‖O‖`, because `∑_{m ≥ 8} k_m γ^{k_m/6} < 3·10⁻⁵` and
`2 exp(12·3·10⁻⁵) < 2.001`. The bound does not depend on `S`, `n`, `γ`. -/
theorem local_sum_constant {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (O : Op n) :
    2 * ‖O‖ * Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ≤
        2 * ‖O‖ * Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) ∧
      2 * Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) < 2.001 ∧
      2 * ‖O‖ * Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ≤ 2.001 * ‖O‖ := by
  obtain ⟨_, h1, h2, h3⟩ := tsum_wordLen_le hγ hγ8
  have h4 : 2 * ‖O‖ * Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ≤
      2 * ‖O‖ * Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have h5 : 2 * Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) < 2.001 := by
    have : Real.exp (12 * (3 * (10 : ℝ)⁻¹ ^ 5)) ≤ 1 / (1 - 12 * (3 * (10 : ℝ)⁻¹ ^ 5)) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h6 : (1 : ℝ) / (1 - 12 * (3 * (10 : ℝ)⁻¹ ^ 5)) < 1.0005 := by norm_num
    linarith
  exact ⟨h4, h5, h4.trans (by nlinarith [norm_nonneg O])⟩

variable (F : WordFamily) {γ : ℝ}

open Classical RotationSystem in
/-- Lines 1096-1120, (3.21) with every printed member, lines 1101-1119, for the rotations of the chain and the union `𝓡` of the
bad intervals: the weighted sum is at most `2‖O‖ ∑_{𝒜 ⊆ 𝒢} ∏_{I ∈ 𝒜} 6γ^{|I|/6} = 2‖O‖ ∏_{I ∈ 𝒢} (1 + 6γ^{|I|/6}) ≤ 2‖O‖ exp(12 ∑_{m ≥ 8} k_m γ^{k_m/6})
≤ 2.001 ‖O‖`. The factor of an interval that is not a word interval is `0` in the first sum (`goodFactor`), because `U_I = 1`. -/
theorem WordFamily.rot_local_sum_chain (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) {S : Interval n} {O : Op n}
    (hO : SupportedIn S.sites O) :
    ∑ J : Interval n with S.sites ⊆ J.sites,
        γ ^ (-(1 / 6 * (uncovered (coveredSites (badEvent γ) ω) (J.sites \ S.sites) : ℝ))) *
          max ‖(F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J‖
            ‖(F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J‖ ≤
        2 * ‖O‖ * ∑ A ∈ (outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I)).powerset, ∏ I ∈ A, goodFactor γ I ∧
      2 * ‖O‖ * ∑ A ∈ (outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I)).powerset, ∏ I ∈ A, goodFactor γ I =
        2 * ‖O‖ * ∏ I ∈ outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I), (1 + goodFactor γ I) ∧
      2 * ‖O‖ * ∏ I ∈ outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I), (1 + goodFactor γ I) ≤ 2 * ‖O‖ *
        Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ∧
      2 * ‖O‖ * Real.exp (12 * ∑' j : ℕ, (wordLen (j + 8) : ℝ) * γ ^ ((wordLen (j + 8) : ℝ) / 6)) ≤ 2.001 * ‖O‖ := by
  have h := F.rot_weighted_sum_le hγ hγ8 ω hO
  have e := Finset.prod_one_add (f := goodFactor γ) (outerSet S (Finset.univ.filter fun I => ω ∈ badEvent γ I))
  refine ⟨?_, ?_, h.2, (local_sum_constant hγ hγ8 O).2.2⟩
  · rw [← e]; exact h.1
  · rw [← e]

/-- The operators `O_J` of the expansion are linear in `O`. -/
theorem RotationSystem.part_linear (R : RotationSystem n) (S : Interval n) (bad : Finset (Interval n)) (J : Interval n) (a b : ℂ)
    (O O' : Op n) : R.part S bad (a • O + b • O') J = a • R.part S bad O J + b • R.part S bad O' J := by
  simp only [RotationSystem.part, RotationSystem.term, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

open Classical in
/-- Line 1113, for the rotations of the chain: for fixed `S` and `J` the operators `O_J` and `O'_J` are linear in `O`, and for fixed
`O` they are measurable functions of the disorder. -/
theorem WordFamily.rot_part_linear_measurable (γ : ℝ) (S J : Interval n) :
    (∀ (ω : Disorder n) (a b : ℂ) (O O' : Op n),
      (F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) (a • O + b • O') J =
          a • (F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J +
            b • (F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O' J ∧
        (F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) (a • O + b • O') J =
          a • (F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J +
            b • (F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O' J) ∧
      ∀ O : Op n, (Measurable fun ω : Disorder n =>
          (F.rot γ ω).adj.part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J) ∧
        Measurable fun ω : Disorder n => (F.rot γ ω).part S (Finset.univ.filter fun I => ω ∈ badEvent γ I) O J := by
  have hR := F.measurable_rotation (n := n) wordRotation γ
  have hbad (I : Interval n) : MeasurableSet {ω : Disorder n | I ∈ Finset.univ.filter fun I => ω ∈ badEvent γ I} := by
    simpa using disorderSigma_le _ _ (measurableSet_badEvent γ I)
  exact ⟨fun ω a b O O' => ⟨RotationSystem.part_linear _ _ _ _ _ _ _ _, RotationSystem.part_linear _ _ _ _ _ _ _ _⟩,
    fun O => ⟨RotationSystem.measurable_part (RotationSystem.measurable_adj hR) hbad S O J,
      RotationSystem.measurable_part hR hbad S O J⟩⟩

end LocalSum

/-- Lines 1135-1141, for every unitary `W`: replacing a unit vector `ψ` by `W† ψ` changes the covariance of two contractions by at
most `6 ‖W - 1‖`. -/
theorem norm_cov_sub_cov_unitary_le {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι → ℂ} (hψ : braket ψ ψ = 1) {W : Matrix ι ι ℂ}
    (hW : W ∈ unitaryGroup ι ℂ) {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖cov ψ A B - cov (Wᴴ *ᵥ ψ) A B‖ ≤ 6 * ‖W - 1‖ := by
  have hW' : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have h1 : braket (Wᴴ *ᵥ ψ) (Wᴴ *ᵥ ψ) = 1 := by
    rw [braket, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul, hW', vecMul_one]
    exact hψ
  refine (norm_cov_sub_cov_le hψ h1 hA hB).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have e : ψ - Wᴴ *ᵥ ψ = (-(W - 1)ᴴ) *ᵥ ψ := by
    rw [conjTranspose_sub, conjTranspose_one, neg_sub, sub_mulVec, one_mulVec]
  have h2 := Matrix.l2_opNorm_mulVec (-(W - 1)ᴴ) (toLp 2 ψ : EuclideanSpace ℂ ι)
  rw [norm_toLp_of_unit hψ, mul_one, norm_neg, l2_opNorm_conjTranspose] at h2
  rw [e]
  simpa using h2

/-! ### The lower bound for the constant, lines 1587-1649 -/

section Obstruction

variable {W : Interaction} {γ c α : ℝ} {n₀ : ℕ} {E : ∀ n, Set (Disorder n)}

/-- The event has positive probability. -/
theorem ObstructionInput.measure_ne_zero {f : ℕ → ℝ} {p q : ℕ → ℕ} (hI : ObstructionInput W γ f p q E n₀) {n : ℕ} (hn : n₀ ≤ n) :
    0 < (disorderMeasure n).real (E n) ∧ disorderMeasure n (E n) ≠ 0 := by
  have h0' : 0 < (disorderMeasure n).real (E n) := (Real.exp_pos _).trans_le (hI.prob n hn)
  exact ⟨h0', fun h => by simp [measureReal_def, h] at h0'⟩

open Classical in
/-- The first line of (4.31), lines 1587-1591 (the rest is `ObstructionInput.intrusion_chain`; for `mainW λ` the premise `hI`
is `mainInput`): `P(X_n | E_n) ≤ P(E_n)⁻¹ ∑_{I ∩ Q_n ≠ ∅, I ⊄ D_n} P(B_I) ≤ n² γ^{c h^α} / P(E_n)`. -/
theorem ObstructionInput.intrusion_union_bound {f : ℕ → ℝ}
    (hI : ObstructionInput W γ f obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (a : ℝ) {n : ℕ} (hn : n₀ ≤ n)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ≤
        1 / (disorderMeasure n).real (E n) *
          ∑ I : Interval n with ¬Disjoint I.sites (middleSites n (deletedSites α a n)) ∧ ¬I.sites ⊆ middleSites n 0,
            (disorderMeasure n).real (B I) ∧
      1 / (disorderMeasure n).real (E n) *
          ∑ I : Interval n with ¬Disjoint I.sites (middleSites n (deletedSites α a n)) ∧ ¬I.sites ⊆ middleSites n 0,
            (disorderMeasure n).real (B I) ≤
        (n : ℝ) ^ 2 * γ ^ (c * (deletedSites α a n : ℝ) ^ α) / (disorderMeasure n).real (E n) := by
  obtain ⟨h0', h0⟩ := hI.measure_ne_zero hn
  set s : Finset (Interval n) := Finset.univ.filter fun I =>
    ¬Disjoint I.sites (middleSites n (deletedSites α a n)) ∧ ¬I.sites ⊆ middleSites n 0
  have h1 : intrusion B (middleSites n 0) (middleSites n (deletedSites α a n)) ⊆ ⋃ I ∈ s, B I := by
    rintro ω ⟨x, hx⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff, coveredSites, coveredInside, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hx
    obtain ⟨hQ, ⟨I, hI, hxI⟩, h3⟩ := hx
    refine Set.mem_iUnion₂.2 ⟨I, ?_, hI⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.not_disjoint_iff.2 ⟨x, hxI, hQ⟩, fun hs => h3 I hs hI hxI⟩
  have hcard : (s.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : s.card ≤ n ^ 2 := by
      have h2 : Function.Injective fun I : Interval n => (I.first, I.last) := fun I J h => by
        obtain ⟨h3, h4⟩ := Prod.mk.inj h
        exact Interval.ext h3 h4
      calc s.card ≤ Fintype.card (Interval n) := Finset.card_le_univ s
        _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective _ h2
        _ = n ^ 2 := by simp [sq]
    exact_mod_cast this
  rw [one_div, inv_mul_eq_div]
  constructor
  · refine (cond_real_le (measurableSet_of_coordSigma (hI.measurable n hn)) _).trans (div_le_div_of_nonneg_right ?_ h0'.le)
    exact (measureReal_mono h1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  · refine div_le_div_of_nonneg_right ?_ h0'.le
    calc _ ≤ ∑ _I ∈ s, γ ^ (c * (deletedSites α a n : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun I hI => (hB.prob_le I).trans ?_
          obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hI).2
          have h4 : (deletedSites α a n : ℝ) ≤ I.len := Nat.cast_le.2 (le_len_of_intrudes h2 h3)
          exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1.le
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h4 hα0.le) hc)
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Lines 1598-1608, (4.32) with every printed member, lines 1599-1608, `Y_n = |Q_n \ 𝓡_n^int|` (for `mainW λ` the premise `hI` is
`mainInput`): `E[ℓ_n(D_n) | E_n] ≥ E[Y_n | E_n] - n P(X_n | E_n) ≥ E Y_n - n e^{-(log n)²} ≥ E ℓ_n([1,n]) - |[1,n] \ Q_n| - n e^{-(log n)²}
≥ E ℓ_n([1,n]) - (47 + 2A + b)(log n)^{2/α}`. -/
theorem ObstructionInput.mean_chain {b : ℝ} (hb : 0 ≤ b)
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n) (hr : 256 ≤ obstructionDist n)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) :
    ∫ ω, (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ) ∂(disorderMeasure n)[|E n] -
        n * ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ≤
      ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n] ∧
    ∫ ω, (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ) ∂disorderMeasure n -
        n * Real.exp (-Real.log n ^ 2) ≤
      ∫ ω, (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ) ∂(disorderMeasure n)[|E n] -
        n * ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ∧
    ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - ((middleSites n (deletedSites α a n))ᶜ.card : ℝ) -
        n * Real.exp (-Real.log n ^ 2) ≤
      ∫ ω, (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ) ∂disorderMeasure n -
        n * Real.exp (-Real.log n ^ 2) ∧
    ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - (47 + 2 * a + b) * Real.log n ^ (2 / α) ≤
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - ((middleSites n (deletedSites α a n))ᶜ.card : ℝ) -
        n * Real.exp (-Real.log n ^ 2) := by
  obtain ⟨h0', h0⟩ := hI.measure_ne_zero hn
  have := cond_isProbabilityMeasure h0
  have hE := hI.measurable n hn
  set D := middleSites n 0
  set Q := middleSites n (deletedSites α a n)
  have hQ : Q ⊆ D := midSites_subset (Nat.zero_le _)
  have hm := measurableSet_mem_coveredSites hB.measurableSet_event
  have h3 (x : Fin n) : MeasurableSet {ω | x ∈ coveredInside B D ω} :=
    disorderSigma_le D _ ((indepSet_mem_coveredInside hB hE).1 x)
  have hX := measurableSet_intrusion hB D Q
  have hi : Integrable (fun ω => (n : ℝ) * (intrusion B D Q).indicator (fun _ => (1 : ℝ)) ω) (disorderMeasure n)[|E n] :=
    ((integrable_const _).indicator hX).const_mul _
  refine ⟨?_, ?_, ?_, (hI.mean_ge hb hγ hγ1 hc hα0 hα1 ha hab hn hlog hr hB).2⟩
  · have e : n * ((disorderMeasure n)[|E n]).real (intrusion B D Q) =
        ∫ ω, (n : ℝ) * (intrusion B D Q).indicator (fun _ => (1 : ℝ)) ω ∂(disorderMeasure n)[|E n] := by
      rw [integral_const_mul, integral_indicator_const _ hX, smul_eq_mul, mul_one]
    rw [e, ← integral_sub (integral_uncovered h3 Q).1 hi]
    refine integral_mono ((integral_uncovered h3 Q).1.sub hi) (integral_uncovered hm D).1 fun ω => ?_
    obtain ⟨h4, h5, h6⟩ := uncovered_eq_of_not_intrusion (B := B) D Q ω
    have h7 : (uncovered (coveredSites B ω) Q : ℝ) ≤ uncovered (coveredSites B ω) D := Nat.cast_le.2 (uncovered_mono hQ)
    have h8 : (uncovered (coveredInside B D ω) Q : ℝ) ≤ n := Nat.cast_le.2 h6
    by_cases hω : ω ∈ intrusion B D Q
    · simp only [Set.indicator_of_mem hω, mul_one]
      linarith [(Nat.cast_nonneg (uncovered (coveredSites B ω) D) : (0 : ℝ) ≤ _)]
    · simp only [Set.indicator_of_notMem hω, mul_zero, sub_zero]
      rw [← h4 hω]; exact h7
  · have e : ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂(disorderMeasure n)[|E n] =
        ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂disorderMeasure n := cond_integral_inside_eq hB hE h0 Q
    rw [e]
    have h4 := hI.cond_intrusion_le_exp hγ hγ1 hc hα0 hα1 ha hab hn hlog hB
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  · refine sub_le_sub_right ?_ _
    have e : (Qᶜ.card : ℝ) = ∫ _ω, (Qᶜ.card : ℝ) ∂disorderMeasure n := by simp
    rw [e, ← integral_sub (integral_uncovered hm _).1 (integrable_const _)]
    refine integral_mono ((integral_uncovered hm _).1.sub (integrable_const _)) (integral_uncovered h3 Q).1 fun ω => ?_
    have h4 : uncovered (coveredSites B ω) Finset.univ ≤ uncovered (coveredSites B ω) Q + Qᶜ.card := by
      rw [uncovered, uncovered, ← Finset.union_compl Q, Finset.union_sdiff_distrib]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
    have h5 := (uncovered_eq_of_not_intrusion (B := B) D Q ω).2.1
    have h6 : (uncovered (coveredSites B ω) Finset.univ : ℝ) ≤ uncovered (coveredInside B D ω) Q + Qᶜ.card := by
      exact_mod_cast h4.trans (Nat.add_le_add_right h5 _)
    simp only [Pi.sub_apply]
    linarith

/-- (4.28) in the form used below: almost surely on `E_n`, `C_n ≥ (1/2) e^{(c|log γ|/2) ℓ_n(D_n)}`. -/
theorem ObstructionInput.ae_exp_le {f : ℕ → ℝ} (hI : ObstructionInput W γ f obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) {n : ℕ} (hn : n₀ ≤ n) {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n}
    {A : ℕ → Interval n → Disorder n → Op n} {Cn : Disorder n → ℝ≥0∞} (hU : IsMeasurableDiagonalization W γ U)
    (hL : TranslateLocality γ c B U A Cn) :
    ∀ᵐ ω ∂disorderMeasure n, ω ∈ E n → ENNReal.ofReal (1 / 2 * Real.exp (c * |Real.log γ| / 2 *
      uncovered (coveredSites B ω) (middleSites n 0))) ≤ Cn ω := by
  have h1 := hI.left n hn
  have h2 := hI.right n hn
  filter_upwards [hI.covariance n hn (by omega) (by omega), ae_force hγ hγ1 hc hU hL (x := 9) (x' := obstructionDist n + 9)
    (D := midSites n (obstructionWordLen n) (obstructionDist n) 0) (by omega) (by omega)
    fun y hy => by rw [mem_midSites] at hy; omega] with ω h3 h4 h5
  exact (h4 (h3 h5)).2

/-- Lines 1610-1636 with every printed member, lines 1610-1620, `0 < p < ∞` (for `mainW λ` the premise `hI` is `mainInput`):
`E C_n^p ≥ 2^{-p} P(E_n) E[exp((p c|log γ|/2) ℓ_n(D_n)) | E_n] ≥ 2^{-p} P(E_n) exp((p c|log γ|/2) E[ℓ_n(D_n) | E_n])`.
The integral of `C_n^p` is a lower integral; `C_n` need not be measurable. -/
theorem ObstructionInput.moment_chain {f : ℕ → ℝ} (hI : ObstructionInput W γ f obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) {n : ℕ} (hn : n₀ ≤ n) {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n}
    {A : ℕ → Interval n → Disorder n → Op n} {Cn : Disorder n → ℝ≥0∞} (hB : CoverCondition γ α c B)
    (hU : IsMeasurableDiagonalization W γ U) (hL : TranslateLocality γ c B U A Cn) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((2 : ℝ) ^ (-p) * (disorderMeasure n).real (E n) *
        ∫ ω, Real.exp (p * c * |Real.log γ| / 2 * uncovered (coveredSites B ω) (middleSites n 0)) ∂(disorderMeasure n)[|E n]) ≤
      ∫⁻ ω, Cn ω ^ p ∂disorderMeasure n ∧
    (2 : ℝ) ^ (-p) * (disorderMeasure n).real (E n) * Real.exp (p * c * |Real.log γ| / 2 *
        ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n]) ≤
      (2 : ℝ) ^ (-p) * (disorderMeasure n).real (E n) *
        ∫ ω, Real.exp (p * c * |Real.log γ| / 2 * uncovered (coveredSites B ω) (middleSites n 0)) ∂(disorderMeasure n)[|E n] := by
  obtain ⟨h0', h0⟩ := hI.measure_ne_zero hn
  have := cond_isProbabilityMeasure h0
  have hE := measurableSet_of_coordSigma (hI.measurable n hn)
  have hf := hI.ae_exp_le hγ hγ1 hc hn hU hL
  have hm := measurableSet_mem_coveredSites hB.measurableSet_event
  set D := middleSites n 0
  set g := p * c * |Real.log γ| / 2 with hg
  set ℓ : Disorder n → ℝ := fun ω => (uncovered (coveredSites B ω) D : ℝ) with hℓ
  have hℓm : Measurable ℓ := measurable_uncovered hB.measurableSet_event D
  have hℓb (ω) : ‖Real.exp (g * ℓ ω)‖ ≤ Real.exp (|g| * n) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 ((uncovered_le_card _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
  have hms : Measurable fun ω => Real.exp (g * ℓ ω) := Real.measurable_exp.comp (hℓm.const_mul _)
  have hei : Integrable (fun ω => Real.exp (g * ℓ ω)) (disorderMeasure n)[|E n] :=
    Integrable.of_bound hms.aestronglyMeasurable _ (Filter.Eventually.of_forall hℓb)
  have hei' : IntegrableOn (fun ω => Real.exp (g * ℓ ω)) (E n) (disorderMeasure n) :=
    Integrable.of_bound hms.aestronglyMeasurable _ (Filter.Eventually.of_forall hℓb)
  constructor
  · have h2 : (disorderMeasure n).real (E n) * ∫ ω, Real.exp (g * ℓ ω) ∂(disorderMeasure n)[|E n] =
        ∫ ω in E n, Real.exp (g * ℓ ω) ∂disorderMeasure n := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc]
      rw [← measureReal_def, mul_inv_cancel₀ h0'.ne', one_mul]
    rw [mul_assoc, h2]
    calc _ = ∫⁻ ω in E n, ENNReal.ofReal (1 / 2 * Real.exp (c * |Real.log γ| / 2 * ℓ ω)) ^ p ∂disorderMeasure n := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hei'.const_mul _)
            (Filter.Eventually.of_forall fun ω => by positivity)]
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
            Real.rpow_neg two_pos.le, one_div, Real.inv_rpow two_pos.le, hg]
          ring_nf
      _ ≤ ∫⁻ ω in E n, Cn ω ^ p ∂disorderMeasure n := by
          refine lintegral_mono_ae ((ae_restrict_iff' hE).2 ?_)
          filter_upwards [hf] with ω hω hωE
          exact ENNReal.rpow_le_rpow (hω hωE) hp.le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := convexOn_exp.map_integral_le (μ := (disorderMeasure n)[|E n]) (f := fun ω => g * ℓ ω)
      Real.continuous_exp.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      ((integral_uncovered hm D).1.const_mul _) hei
    rwa [integral_const_mul] at this

/-- Lines 1610-1636 with every printed member, lines 1621-1631, `0 < p < ∞` (for `mainW λ` the premise `hI` is `mainInput`):
`log ‖C_n‖_{L^p} ≥ (1/p) log P(E_n) - log 2 + (c|log γ|/2) E[ℓ_n(D_n) | E_n] ≥ (c|log γ|/2) E ℓ_n([1,n]) - (b/p)(log n)² - K h`,
`h = ⌈A (log n)^{2/α}⌉`, with `K = ((c|log γ|/2)(47 + 2A + b) + log 2)/A`, which does not depend on `n`, `p` or the data. The logarithm of the norm has
values in `[-∞, ∞]`. -/
theorem ObstructionInput.log_norm_chain {b : ℝ} (hb : 0 ≤ b)
    (hI : ObstructionInput W γ (fun n => b * Real.log n ^ 2) obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a)
    (hab : b + 3 ≤ c * |Real.log γ| * a ^ α) {n : ℕ} (hn : n₀ ≤ n) (hlog : 1 ≤ Real.log n) (hr : 256 ≤ obstructionDist n)
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} {A : ℕ → Interval n → Disorder n → Op n}
    {Cn : Disorder n → ℝ≥0∞} (hB : CoverCondition γ α c B) (hU : IsMeasurableDiagonalization W γ U)
    (hL : TranslateLocality γ c B U A Cn) {p : ℝ} (hp : 0 < p) :
    ((1 / p * Real.log ((disorderMeasure n).real (E n)) - Real.log 2 + c * |Real.log γ| / 2 *
        ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n] : ℝ) : EReal) ≤
      ENNReal.log (eLpNorm Cn (ENNReal.ofReal p) (disorderMeasure n)) ∧
    c * |Real.log γ| / 2 * ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
        b / p * Real.log n ^ 2 - (c * |Real.log γ| / 2 * (47 + 2 * a + b) + Real.log 2) / a * deletedSites α a n ≤
      1 / p * Real.log ((disorderMeasure n).real (E n)) - Real.log 2 + c * |Real.log γ| / 2 *
        ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n] := by
  obtain ⟨h0', h0⟩ := hI.measure_ne_zero hn
  set M := ∫ ω, (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ∂(disorderMeasure n)[|E n]
  set L := ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n
  set g := c * |Real.log γ| / 2 with hg
  have hg0 : 0 ≤ g := by positivity
  constructor
  · set y := 1 / p * Real.log ((disorderMeasure n).real (E n)) - Real.log 2 + g * M with hy
    have h1 := hI.moment_chain hγ hγ1 hc hn hB hU hL hp
    have h2 : ENNReal.ofReal (Real.exp (p * y)) ≤ ∫⁻ ω, Cn ω ^ p ∂disorderMeasure n := by
      refine le_trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h1.2)) h1.1
      have e : p * y = Real.log 2 * (-p) + Real.log ((disorderMeasure n).real (E n)) + p * c * |Real.log γ| / 2 * M := by
        rw [hy, hg]; field_simp; ring
      rw [e, Real.exp_add, Real.exp_add, Real.exp_log h0', Real.rpow_def_of_pos two_pos]
    have h3 : ENNReal.ofReal (Real.exp y) ≤ eLpNorm Cn (ENNReal.ofReal p) (disorderMeasure n) := by
      refine le_eLpNorm_of_le_lintegral (ENNReal.ofReal_pos.2 hp) (fun h => absurd h ENNReal.ofReal_ne_top) fun _ => ?_
      rwa [ENNReal.toReal_ofReal hp.le]
    have h4 := ENNReal.log_le_log h3
    rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h4
  · have h1 := hI.mean_ge hb hγ hγ1 hc hα0 hα1 ha hab hn hlog hr hB
    have h2 := mul_le_mul_of_nonneg_left (h1.2.trans h1.1) hg0
    have h3 : -(b * Real.log n ^ 2) ≤ Real.log ((disorderMeasure n).real (E n)) :=
      (Real.le_log_iff_exp_le h0').2 (hI.prob n hn)
    have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hp).le
    have h5 : 1 ≤ Real.log n ^ (2 / α) := Real.one_le_rpow hlog (by positivity)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h6 : a * Real.log n ^ (2 / α) ≤ deletedSites α a n := Nat.le_ceil _
    have h7 : (g * (47 + 2 * a + b) + Real.log 2) * Real.log n ^ (2 / α) ≤
        (g * (47 + 2 * a + b) + Real.log 2) / a * deletedSites α a n := by
      calc _ = (g * (47 + 2 * a + b) + Real.log 2) / a * (a * Real.log n ^ (2 / α)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 hl2.le
    have h9 : 1 / p * -(b * Real.log n ^ 2) = -(b / p * Real.log n ^ 2) := by ring
    rw [h9] at h4
    linarith

/-- The argument of lines 1644-1649 with every printed member, `s = 2 log(2C)/(c|log γ|)`: if `C_n ≤ C` almost surely, then almost surely
on `E_n \ X_n` one has `Y_n = ℓ_n(Q_n) ≤ ℓ_n(D_n) ≤ s`, and `P(ℓ_n(Q_n) > s) ≤ P(Y_n > s) = P(Y_n > s | E_n) ≤ P(X_n | E_n)`. -/
theorem ObstructionInput.bounded_constant_chain {f : ℕ → ℝ}
    (hI : ObstructionInput W γ f obstructionWordLen obstructionDist E n₀)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (a : ℝ) {n : ℕ} (hn : n₀ ≤ n)
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} {A : ℕ → Interval n → Disorder n → Op n}
    {Cn : Disorder n → ℝ≥0∞} (hB : CoverCondition γ α c B) (hU : IsMeasurableDiagonalization W γ U)
    (hL : TranslateLocality γ c B U A Cn) {C : ℝ} (hC : ∀ᵐ ω ∂disorderMeasure n, Cn ω ≤ ENNReal.ofReal C) :
    (∀ᵐ ω ∂disorderMeasure n, ω ∈ E n \ intrusion B (middleSites n 0) (middleSites n (deletedSites α a n)) →
      uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) =
          uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) ∧
        uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) ≤ uncovered (coveredSites B ω) (middleSites n 0) ∧
        (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ≤ 2 * Real.log (2 * C) / (c * |Real.log γ|)) ∧
    (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
        (uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) : ℝ)} ≤
      (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
        (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ∧
    (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
        (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} =
      ((disorderMeasure n)[|E n]).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
        (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ∧
    ((disorderMeasure n)[|E n]).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
        (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ≤
      ((disorderMeasure n)[|E n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) := by
  obtain ⟨h0', h0⟩ := hI.measure_ne_zero hn
  have hE := hI.measurable n hn
  have hE' := measurableSet_of_coordSigma hE
  have hLg := mul_pos hc (abs_log_pos hγ hγ1)
  have hexp := hI.ae_exp_le hγ hγ1 hc.le hn hU hL
  set t := 2 * Real.log (2 * C) / (c * |Real.log γ|) with ht
  set D := middleSites n 0
  set Q := middleSites n (deletedSites α a n)
  have hQD : Q ⊆ D := midSites_subset (Nat.zero_le _)
  have hYm : MeasurableSet[disorderSigma D] {ω | t < (uncovered (coveredInside B D ω) Q : ℝ)} := by
    have h4 := @measurable_uncovered_of _ n (disorderSigma D) _ (indepSet_mem_coveredInside hB hE).1 Q
    exact h4 measurableSet_Ioi
  have hforce : ∀ᵐ ω ∂disorderMeasure n, ω ∈ E n \ intrusion B D Q →
      uncovered (coveredInside B D ω) Q = uncovered (coveredSites B ω) Q ∧
        uncovered (coveredSites B ω) Q ≤ uncovered (coveredSites B ω) D ∧ (uncovered (coveredSites B ω) D : ℝ) ≤ t := by
    filter_upwards [hC, hexp] with ω h3 h5 h6
    refine ⟨((uncovered_eq_of_not_intrusion (B := B) D Q ω).1 h6.2).symm, uncovered_mono hQD, ?_⟩
    have h7 := (h5 h6.1).trans h3
    have h8 : 1 / 2 * Real.exp (c * |Real.log γ| / 2 * uncovered (coveredSites B ω) D) ≤ C := by
      by_contra h9
      rw [not_le] at h9
      exact absurd h7 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h9))
    have h10 := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (c * |Real.log γ| / 2 *
      uncovered (coveredSites B ω) D) ≤ 2 * C)
    rw [Real.log_exp] at h10
    rw [ht, le_div_iff₀ hLg]
    linarith
  refine ⟨hforce, ?_, ?_, ?_⟩
  · refine measureReal_mono fun ω hω => ?_
    have : (uncovered (coveredSites B ω) Q : ℝ) ≤ uncovered (coveredInside B D ω) Q :=
      Nat.cast_le.2 (uncovered_eq_of_not_intrusion (B := B) D Q ω).2.1
    exact lt_of_lt_of_le hω this
  · exact (cond_real_eq_of_indepSet hE' (disorderSigma_le D _ hYm) h0 ((indepSet_mem_coveredInside hB hE).2 _ hYm)).symm
  · have := cond_isProbabilityMeasure h0
    have h3 : ∀ᵐ ω ∂(disorderMeasure n)[|E n], ω ∉ intrusion B D Q → (uncovered (coveredInside B D ω) Q : ℝ) ≤ t := by
      refine Measure.ae_smul_measure (c := (disorderMeasure n (E n))⁻¹) ((ae_restrict_iff' hE').2 ?_)
      filter_upwards [hforce] with ω h4 h5 h6
      obtain ⟨h7, h8, h9⟩ := h4 ⟨h5, h6⟩
      rw [h7]
      exact (Nat.cast_le.2 h8).trans h9
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h3] with ω h4 h5
    by_contra h6
    exact absurd h5 (not_lt.2 (h4 h6))

/-- Lines 1638-1649, for `mainW λ` and the event `E_n` of the proof, `b = 27(1 + |log γ|)`: one `n₀` serves all `C` and all data, and for
`n ≥ n₀` the argument of lines 1644-1649 holds with every printed member and ends with `P(ℓ_n(Q_n) > s) ≤ e^{-(log n)²}`. -/
theorem mainW_bounded_constant_chain {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {a : ℝ} (ha : 0 < a) (hab : rareConst γ + 3 ≤ c * |Real.log γ| * a ^ α) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U → TranslateLocality γ c B U A Cn →
        ∀ C : ℝ, (∀ᵐ ω ∂disorderMeasure n, Cn ω ≤ ENNReal.ofReal C) → ∀ s : ℝ, s = 2 * Real.log (2 * C) / (c * |Real.log γ|) →
          (∀ᵐ ω ∂disorderMeasure n, ω ∈ mainEvent γ n \ intrusion B (middleSites n 0) (middleSites n (deletedSites α a n)) →
            uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) =
                uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) ∧
              uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) ≤ uncovered (coveredSites B ω) (middleSites n 0) ∧
              (uncovered (coveredSites B ω) (middleSites n 0) : ℝ) ≤ s) ∧
          (disorderMeasure n).real {ω | s < (uncovered (coveredSites B ω) (middleSites n (deletedSites α a n)) : ℝ)} ≤
            (disorderMeasure n).real {ω | s <
              (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ∧
          (disorderMeasure n).real {ω | s <
              (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} =
            ((disorderMeasure n)[|mainEvent γ n]).real {ω | s <
              (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ∧
          ((disorderMeasure n)[|mainEvent γ n]).real {ω | s <
              (uncovered (coveredInside B (middleSites n 0) ω) (middleSites n (deletedSites α a n)) : ℝ)} ≤
            ((disorderMeasure n)[|mainEvent γ n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ∧
          ((disorderMeasure n)[|mainEvent γ n]).real (intrusion B (middleSites n 0) (middleSites n (deletedSites α a n))) ≤
            Real.exp (-Real.log n ^ 2) := by
  have hγ1 : γ < 1 := by linarith
  obtain ⟨n₁, _, hlarge, hI⟩ := mainInput h0 h1 hγ hγ8
  refine ⟨n₁, fun n hn B U A Cn hB hU hL C hC s hs => ?_⟩
  subst hs
  obtain ⟨h2, h3, h4, h5⟩ := hI.bounded_constant_chain hγ hγ1 hc a hn hB hU hL hC
  exact ⟨h2, h3, h4, h5, hI.cond_intrusion_le_exp hγ hγ1 hc.le hα0 hα1 ha hab hn (hlarge n hn).2 hB⟩

end Obstruction

end SpinCorrelations
