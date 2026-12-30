module

public import SpinCorrelations.Lib.Prob.AffineUniform
public import SpinCorrelations.Lib.Prob.EffFieldLaw
public import SpinCorrelations.Lib.Rot.Count
public import SpinCorrelations.Definitions

/-! # The events `B_I` of Section 3: measurability and probability -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Set

/-- The field `h_{a_j}` enters `v_j` with coefficient one and no other `v_i`. -/
theorem effField_update {n : ℕ} (γ : ℝ) (ω : Disorder n) (m a : ℕ) (hf : a + wordLen m ≤ n) (j i : Fin m)
    (u : unitInterval) :
    effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) u : Disorder n) m a hf i =
      effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) 0 : Disorder n) m a hf i +
        if i = j then (u : ℝ) else 0 := by
  have h1 : (⟨a + 6 + 4 * i, by have := i.2; unfold wordLen at hf; omega⟩ : Fin n) ≠ plusSite m a hf j := by
    simp only [plusSite, ne_eq, Fin.mk.injEq]; omega
  simp only [effField, siteField, bondCoupling, field, amplitude, Function.update_of_ne Sum.inr_ne_inl,
    Function.update_of_ne (fun h => h1 (Sum.inl_injective h))]
  by_cases hij : i = j
  · subst hij
    have h2 : (⟨a + 5 + 4 * i, by have := i.2; unfold wordLen at hf; omega⟩ : Fin n) = plusSite m a hf i := rfl
    simp only [h2, Function.update_self, ite_true, Set.Icc.coe_zero]
    ring
  · have h2 : (⟨a + 5 + 4 * i, by have := i.2; unfold wordLen at hf; omega⟩ : Fin n) ≠ plusSite m a hf j := by
      simp only [plusSite, ne_eq, Fin.mk.injEq]
      exact fun h => hij (Fin.ext (by omega))
    simp only [Function.update_of_ne (fun h => h2 (Sum.inl_injective h)), hij, ite_false, add_zero]

/-- Lines 945-948. For `s ≠ s'` choose `j` with `s_j ≠ s'_j`. Given all the disorder except `h_{a_j}`,
`(s - s')·v` is affine in `h_{a_j}` with slope `2` or `-2`. -/
theorem signDot_sub_affine {n : ℕ} (γ : ℝ) (m a : ℕ) (hf : a + wordLen m ≤ n) {s s' : SignVec m} (hs : s ≠ s') :
    ∃ (j : Fin m) (c : ℝ), s j ≠ s' j ∧ |c| = 2 ∧ ∀ (ω : Disorder n) (u : unitInterval),
      signDot s (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) u : Disorder n) m a hf) -
        signDot s' (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) u : Disorder n) m a hf) =
      (signDot s (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) 0 : Disorder n) m a hf) -
        signDot s' (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) 0 : Disorder n) m a hf)) +
        c * u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
  refine ⟨j, (spin (s j) : ℝ) - spin (s' j), hj, ?_, fun ω u => ?_⟩
  · cases h1 : s j <;> cases h2 : s' j <;> simp_all [spin] <;> norm_num
  · have key : ∀ r : SignVec m,
        signDot r (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) u : Disorder n) m a hf) =
        signDot r (effField γ (Function.update ω (Sum.inl (plusSite m a hf j)) 0 : Disorder n) m a hf) +
          spin (r j) * u := by
      intro r
      unfold signDot
      simp_rw [effField_update γ ω m a hf j _ u, mul_add, Finset.sum_add_distrib]
      simp
    rw [key, key]; ring

theorem measurable_signDot_effField {n : ℕ} (γ : ℝ) (m a : ℕ) (hf : a + wordLen m ≤ n) (s : SignVec m) :
    Measurable fun ω : Disorder n => signDot s (effField γ ω m a hf) := by
  unfold signDot
  exact Finset.measurable_sum _ fun i _ => (measurable_effField γ m a hf i).const_mul _

/-- First part, lines 948-950: `P(|(s-s')·v| < ε) ≤ ε`. -/
theorem prob_signDot_sub_lt_le {n : ℕ} (γ : ℝ) (m a : ℕ) (hf : a + wordLen m ≤ n) {s s' : SignVec m}
    (hs : s ≠ s') {ε : ℝ} (hε : 0 ≤ ε) :
    disorderMeasure n {ω | |signDot s (effField γ ω m a hf) - signDot s' (effField γ ω m a hf)| < ε} ≤
      ENNReal.ofReal ε := by
  obtain ⟨j, c, -, hc, h⟩ := signDot_sub_affine γ m a hf hs
  exact prob_affine_lt_le (Sum.inl (plusSite m a hf j))
    ((measurable_signDot_effField γ m a hf s).sub (measurable_signDot_effField γ m a hf s')) hc.ge h hε

/-- For a word interval, `B_I` is the event that two of the numbers `s·v` are closer than `γ^{k/2}`. -/
theorem badEvent_eq {n : ℕ} (γ : ℝ) (I : Interval n) {m : ℕ} (hm : 8 ≤ m) (h : I.len = wordLen m) :
    badEvent γ I = ⋃ p : {p : SignVec m × SignVec m // p.1 ≠ p.2},
      {ω | |signDot p.1.1 (effField γ ω m I.first (h ▸ I.first_add_len_le)) -
        signDot p.1.2 (effField γ ω m I.first (h ▸ I.first_add_len_le))| < γ ^ ((wordLen m : ℝ) / 2)} := by
  have hf : (I.first : ℕ) + wordLen m ≤ n := h ▸ I.first_add_len_le
  have hn : ∀ x y : ℝ, ‖((x : ℂ) - (y : ℂ))‖ = |x - y| := fun x y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨m', h', _, hg⟩
    obtain rfl : m = m' := by have := h.symm.trans h'; unfold wordLen at this; omega
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨s, s', hs, hlt⟩ := exists_close_of_gap_diagonal_lt hg
    exact ⟨⟨(s, s'), hs⟩, by rw [hn] at hlt; exact hlt⟩
  · rintro ⟨⟨⟨s, s'⟩, hs⟩, hlt⟩
    refine ⟨m, h, hm, (gap_diagonal_le _ hs).trans_lt ?_⟩
    rw [hn]; exact hlt

/-- `B_I` is empty unless `I` is a word interval (lines 940-941). -/
theorem badEvent_eq_empty {n : ℕ} (γ : ℝ) (I : Interval n) (h : ∀ m, 8 ≤ m → I.len ≠ wordLen m) :
    badEvent γ I = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨m, h', hm, _⟩ => h m hm h'

/-- Lines 948-950: `P(B_I) ≤ 4^m γ^{k/2}`. -/
theorem prob_badEvent_le_four_pow {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (I : Interval n) {m : ℕ} (hm : 8 ≤ m)
    (h : I.len = wordLen m) :
    disorderMeasure n (badEvent γ I) ≤ ENNReal.ofReal (4 ^ m * γ ^ ((wordLen m : ℝ) / 2)) := by
  have hε : 0 ≤ γ ^ ((wordLen m : ℝ) / 2) := (Real.rpow_pos_of_pos hγ _).le
  rw [badEvent_eq γ I hm h]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun p _ => prob_signDot_sub_lt_le γ m I.first _ p.2 hε).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 4 = ((4 : ℕ) : ENNReal) by norm_num,
    ← Nat.cast_pow]
  refine Nat.cast_le.2 ((Finset.card_le_univ _).trans ((Fintype.card_subtype_le _).trans_eq ?_))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
  norm_num

/-- The numbers, lines 950-952: `4^m γ^{k/6} ≤ 2^{2m-k/2} = 2^{-5}`, so `4^m γ^{k/2} ≤ γ^{k/3}`. -/
theorem four_pow_mul_rpow_le {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    (4 : ℝ) ^ m * γ ^ ((wordLen m : ℝ) / 6) ≤ (2 : ℝ) ^ (2 * (m : ℝ) - (wordLen m : ℝ) / 2) ∧
      (2 : ℝ) ^ (2 * (m : ℝ) - (wordLen m : ℝ) / 2) = 2⁻¹ ^ 5 ∧
        (4 : ℝ) ^ m * γ ^ ((wordLen m : ℝ) / 2) ≤ γ ^ ((wordLen m : ℝ) / 3) := by
  have hk : (wordLen m : ℝ) = 4 * m + 10 := by simp [wordLen]
  have h8 : ((1 : ℝ) / 8) = 2 ^ (-3 : ℝ) := by
    rw [Real.rpow_neg zero_le_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h4 : (4 : ℝ) ^ m = 2 ^ (2 * (m : ℝ)) := by
    rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]; norm_num
  have h1 : (4 : ℝ) ^ m * γ ^ ((wordLen m : ℝ) / 6) ≤ (2 : ℝ) ^ (2 * (m : ℝ) - (wordLen m : ℝ) / 2) := by
    have : γ ^ ((wordLen m : ℝ) / 6) ≤ 2 ^ (-(wordLen m : ℝ) / 2) := by
      refine (Real.rpow_le_rpow hγ.le hγ8 (by positivity)).trans_eq ?_
      rw [h8, ← Real.rpow_mul zero_le_two]; congr 1; ring
    calc _ ≤ (2 : ℝ) ^ (2 * (m : ℝ)) * 2 ^ (-(wordLen m : ℝ) / 2) := by
          rw [h4]; exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have h2 : (2 : ℝ) ^ (2 * (m : ℝ) - (wordLen m : ℝ) / 2) = 2⁻¹ ^ 5 := by
    rw [hk, show 2 * (m : ℝ) - (4 * m + 10) / 2 = -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  refine ⟨h1, h2, ?_⟩
  have h3 : γ ^ ((wordLen m : ℝ) / 2) = γ ^ ((wordLen m : ℝ) / 6) * γ ^ ((wordLen m : ℝ) / 3) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  rw [h3, ← mul_assoc]
  refine mul_le_of_le_one_left (Real.rpow_pos_of_pos hγ _).le (h1.trans ?_)
  rw [h2]; norm_num

/-- Lines 950-952: `P(B_I) ≤ γ^{|I|/3}`, for every interval `I`. -/
theorem prob_badEvent_le_third {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (I : Interval n) :
    (disorderMeasure n).real (badEvent γ I) ≤ γ ^ ((I.len : ℝ) / 3) := by
  have h0 : 0 ≤ γ ^ ((I.len : ℝ) / 3) := (Real.rpow_pos_of_pos hγ _).le
  by_cases h : ∃ m, 8 ≤ m ∧ I.len = wordLen m
  · obtain ⟨m, hm, h⟩ := h
    refine ENNReal.toReal_le_of_le_ofReal h0 ((prob_badEvent_le_four_pow hγ I hm h).trans ?_)
    rw [h]
    exact ENNReal.ofReal_le_ofReal (four_pow_mul_rpow_le hγ hγ8 m).2.2
  · push Not at h
    rw [badEvent_eq_empty γ I h, measureReal_empty]; exact h0

/-- Line 953: `P(B_I) ≤ γ^{|I|^α/6}` for every `α ∈ (0,1)` and every interval. -/
theorem prob_badEvent_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {α : ℝ} (hα1 : α < 1) (I : Interval n) :
    (disorderMeasure n).real (badEvent γ I) ≤ γ ^ (1 / 6 * (I.len : ℝ) ^ α) := by
  refine (prob_badEvent_le_third hγ hγ8 I).trans
    (Real.rpow_le_rpow_of_exponent_ge hγ (hγ8.trans (by norm_num)) ?_)
  have h1 : (1 : ℝ) ≤ I.len := by exact_mod_cast I.len_pos
  have h2 : (I.len : ℝ) ^ α ≤ (I.len : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hα1.le
  rw [Real.rpow_one] at h2
  linarith

/-- The parameters `v_j` of a word on `I` are functions of the disorder in `I`: `a_1 - 1` is the 5th letter and
`a_m + 2` the letter `4m + 4` (lines 944-945). -/
theorem measurable_effField_disorderSigma {n : ℕ} (γ : ℝ) (m : ℕ) (I : Interval n) (h : I.len = wordLen m)
    (hf : (I.first : ℕ) + wordLen m ≤ n) (j : Fin m) :
    Measurable[disorderSigma I.sites] fun ω : Disorder n => effField γ ω m I.first hf j := by
  have hl := I.last_eq
  have hj := j.2
  rw [h] at hl
  unfold wordLen at hl hf
  have hfield : ∀ x : Fin n, x ∈ I.sites → Measurable[disorderSigma I.sites] fun ω : Disorder n => field ω x :=
    fun x hx => Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le x hx le_rfl))
  have hamp : ∀ J : Interval n, J.sites ⊆ I.sites →
      Measurable[disorderSigma I.sites] fun ω : Disorder n => amplitude ω J :=
    fun J hJ => Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le J hJ le_rfl))
  unfold effField siteField bondCoupling
  refine Measurable.sub (Measurable.sub (Measurable.sub ?_ ?_) ?_) ?_
  · refine (hfield _ (Interval.mem_sites.2 ?_)).add ((hamp _ (Interval.sites_subset.2 ?_)).const_mul _) <;>
      simp only [Interval.ofStartLen] <;> omega
  · refine (hfield _ (Interval.mem_sites.2 ?_)).add ((hamp _ (Interval.sites_subset.2 ?_)).const_mul _) <;>
      simp only [Interval.ofStartLen] <;> omega
  · refine (hamp _ (Interval.sites_subset.2 ?_)).const_mul _
    simp only [Interval.ofStartLen]; omega
  · refine (hamp _ (Interval.sites_subset.2 ?_)).const_mul _
    simp only [Interval.ofStartLen]; omega

theorem measurable_signDot {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (s : SignVec m) {v : Ω → Fin m → ℝ}
    (hv : ∀ j, Measurable fun ω => v ω j) : Measurable fun ω => signDot s (v ω) := by
  unfold signDot
  exact Finset.measurable_sum _ fun i _ => (hv i).const_mul _

theorem measurableSet_abs_sub_lt {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (c : ℝ) : MeasurableSet {ω | |f ω - g ω| < c} :=
  measurableSet_lt (continuous_abs.measurable.comp (hf.sub hg)) measurable_const

/-- Lines 943-945: `B_I` is an event of the disorder in `I`. -/
theorem measurableSet_badEvent {n : ℕ} (γ : ℝ) (I : Interval n) :
    MeasurableSet[disorderSigma I.sites] (badEvent γ I) := by
  by_cases h : ∃ m, 8 ≤ m ∧ I.len = wordLen m
  · obtain ⟨m, hm, h⟩ := h
    have hf : (I.first : ℕ) + wordLen m ≤ n := h ▸ I.first_add_len_le
    rw [badEvent_eq γ I hm h]
    have hs : ∀ s : SignVec m, Measurable[disorderSigma I.sites]
        fun ω : Disorder n => signDot s (effField γ ω m I.first hf) := fun s =>
      @measurable_signDot _ (disorderSigma I.sites) m s _ (measurable_effField_disorderSigma γ m I h hf)
    exact @MeasurableSet.iUnion _ _ (disorderSigma I.sites) _ _ fun p =>
      @measurableSet_abs_sub_lt _ (disorderSigma I.sites) _ _ (hs p.1.1) (hs p.1.2) _
  · push Not at h
    rw [badEvent_eq_empty γ I h]; exact @MeasurableSet.empty _ (disorderSigma I.sites)

end SpinCorrelations

end
