module

public import SpinCorrelations.Lib.Rot.Count
public import SpinCorrelations.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The random set `𝓡_n` under the cover condition: measurability, the bound (1.11) and the mean of `ℓ_n`. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {γ α c : ℝ} {B : Interval n → Set (Disorder n)}

/-- An event of the disorder in `S` is an event. -/
theorem disorderSigma_le (S : Finset (Fin n)) : disorderSigma S ≤ (inferInstance : MeasurableSpace (Disorder n)) := by
  have h1 (x : Fin n) : Measurable fun ω : Disorder n => field ω x :=
    measurable_subtypeVal.comp (measurable_pi_apply _)
  have h2 (J : Interval n) : Measurable fun ω : Disorder n => amplitude ω J :=
    measurable_subtypeVal.comp (measurable_pi_apply _)
  exact sup_le (iSup₂_le fun x _ => (h1 x).comap_le) (iSup₂_le fun J _ => (h2 J).comap_le)

theorem CoverCondition.measurableSet_event (hB : CoverCondition γ α c B) (I : Interval n) :
    MeasurableSet (B I) := disorderSigma_le _ _ (hB.measurableSet I)

theorem setOf_mem_coveredSites (B : Interval n → Set (Disorder n)) (x : Fin n) :
    {ω | x ∈ coveredSites B ω} = ⋃ I ∈ Finset.univ.filter fun I : Interval n => x ∈ I.sites, B I := by
  ext ω
  simp [coveredSites, and_comm]

theorem measurableSet_mem_coveredSites (hB : ∀ I, MeasurableSet (B I)) (x : Fin n) :
    MeasurableSet {ω | x ∈ coveredSites B ω} := by
  rw [setOf_mem_coveredSites]
  exact Finset.measurableSet_biUnion _ fun I _ => hB I

theorem uncovered_eq_sum (R S : Finset (Fin n)) :
    (uncovered R S : ℝ) = ∑ x ∈ S, if x ∈ R then (0 : ℝ) else 1 := by
  rw [uncovered, Finset.card_eq_sum_ones, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ R <;> simp [h]

theorem uncovered_le_card (R S : Finset (Fin n)) : uncovered R S ≤ S.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem uncovered_mono {R S S' : Finset (Fin n)} (h : S ⊆ S') : uncovered R S ≤ uncovered R S' :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff h le_rfl)

theorem measurable_uncovered (hB : ∀ I, MeasurableSet (B I)) (S : Finset (Fin n)) :
    Measurable fun ω => (uncovered (coveredSites B ω) S : ℝ) := by
  simp only [uncovered_eq_sum]
  exact Finset.measurable_fun_sum _ fun x _ =>
    Measurable.ite (measurableSet_mem_coveredSites hB x) measurable_const measurable_const

/-- `ℓ_n(S)` is a bounded measurable function (lines 353-357), so its expectation is a genuine one, under every finite law. -/
theorem integrable_uncovered_of_measurableSet (hB : ∀ I, MeasurableSet (B I)) (S : Finset (Fin n))
    (μ : Measure (Disorder n)) [IsFiniteMeasure μ] :
    Integrable (fun ω => (uncovered (coveredSites B ω) S : ℝ)) μ := by
  refine Integrable.of_bound (measurable_uncovered hB S).aestronglyMeasurable (S.card : ℝ)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast uncovered_le_card _ _

/-- The series (1.11) converges. -/
theorem summable_coverSeries (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α) :
    Summable fun j : ℕ => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α) := by
  have ha : 0 < c * -Real.log γ := mul_pos hc (neg_pos.2 (Real.log_neg hγ hγ1))
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop ha (-(3 / α))).comp_tendsto
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1)) ?_
  have h2 := (Asymptotics.isBigO_refl (fun j : ℕ => (j : ℝ)) atTop).mul h1.isBigO
  refine (h2.congr' ?_ ?_)
  · refine Eventually.of_forall fun j => ?_
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hγ]
    ring_nf
  · filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hj'.le]
    nth_rewrite 1 [← Real.rpow_one (j : ℝ)]
    rw [← Real.rpow_add hj']
    congr 1
    field_simp
    norm_num

/-- Lines 382-386, (1.11): the union bound over the at most `j` intervals of length `j` that contain `x` gives
`P(x ∈ 𝓡_n) ≤ ∑_j j γ^{c j^α}`, and the series converges. -/
theorem prob_mem_coveredSites_le (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α)
    (hB : CoverCondition γ α c B) (x : Fin n) :
    (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤ coverSeries γ α c := by
  rw [setOf_mem_coveredSites]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun I _ => hB.prob_le I).trans ?_
  have := sum_intervals_mem_le_tsum x (fun _ => True) (f := fun j => γ ^ (c * (j : ℝ) ^ α))
    (fun _ => by positivity) (summable_coverSeries hγ hγ1 hc hα)
  simpa [coverSeries] using this

/-- Lines 387-388: for fixed `c`, `α` the series tends to `0` as `γ` decreases to `0`, by dominated convergence:
every term is increasing in `γ` and tends to `0`. -/
theorem tendsto_coverSeries_zero (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun γ => coverSeries γ α c) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun γ (j : ℕ) => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)) (g := fun _ => (0 : ℝ))
    (bound := fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ (c * (j : ℝ) ^ α))
    (summable_coverSeries (by norm_num) (by norm_num) hc hα) ?_ ?_
  · simpa [coverSeries] using h
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have he : 0 < c * (j : ℝ) ^ α := by positivity
      have h1 : Tendsto (fun γ : ℝ => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)) (𝓝 0)
          (𝓝 ((j : ℝ) * (0 : ℝ) ^ (c * (j : ℝ) ^ α))) :=
        ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto).const_mul _
      rw [Real.zero_rpow he.ne', mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with γ hγ j
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hγ.1.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hγ.1.le hγ.2.le (by positivity))
      (Nat.cast_nonneg _)

/-- Lines 388-389: `E ℓ_n([1,n]) = ∑_x P(x ∉ 𝓡_n) ≥ (1 - ρ) n`. -/
theorem mean_uncovered_univ_ge (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α)
    (hB : CoverCondition γ α c B) :
    (1 - coverSeries γ α c) * n ≤
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n := by
  have hm := measurableSet_mem_coveredSites hB.measurableSet_event
  have e (x : Fin n) : (fun ω => if x ∈ coveredSites B ω then (0 : ℝ) else 1) =
      {ω | x ∈ coveredSites B ω}ᶜ.indicator fun _ => 1 := by
    funext ω
    by_cases h : x ∈ coveredSites B ω <;> simp [h]
  simp only [uncovered_eq_sum]
  rw [integral_finsetSum _ fun x _ => by
    rw [e]; exact (integrable_const _).indicator (hm x).compl]
  have h1 (x : Fin n) : 1 - coverSeries γ α c ≤
      ∫ ω, (if x ∈ coveredSites B ω then (0 : ℝ) else 1) ∂disorderMeasure n := by
    rw [e, integral_indicator_const _ (hm x).compl, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub (hm x)]
    linarith [prob_mem_coveredSites_le hγ hγ1 hc hα hB x]
  calc _ = ∑ _x : Fin n, (1 - coverSeries γ α c) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x

end SpinCorrelations
