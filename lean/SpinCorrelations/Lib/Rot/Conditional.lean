module

public import SpinCorrelations.Lib.Rot.Middle
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! Conditioning on an event that uses no coordinate inside `D`: the conditional mean of `ℓ_n(D)`, and Jensen's inequality for the
exponential of `ℓ_n(D)` (lines 1599-1634). The constant `C_n` need not be measurable. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {γ α c : ℝ} {B : Interval n → Set (Disorder n)} {E : Set (Disorder n)}

theorem measurableSet_of_coordSigma {s : Set (Fin n ⊕ Interval n)} (h : MeasurableSet[coordSigma s] E) :
    MeasurableSet E := coordSigma_le s _ h

theorem cond_real_eq_of_indepSet {G : Set (Disorder n)} (hE : MeasurableSet E) (hG : MeasurableSet G)
    (h0 : disorderMeasure n E ≠ 0) (h : IndepSet E G (disorderMeasure n)) :
    ((disorderMeasure n)[|E]).real G = (disorderMeasure n).real G := by
  rw [measureReal_def, measureReal_def, cond_apply hE,
    (indepSet_iff_measure_inter_eq_mul hE hG (disorderMeasure n)).1 h, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

theorem cond_real_le (hE : MeasurableSet E) (G : Set (Disorder n)) :
    ((disorderMeasure n)[|E]).real G ≤ (disorderMeasure n).real G / (disorderMeasure n).real E := by
  rw [measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) measureReal_nonneg

/-- The number of sites of `Q` outside a random set, as an integral of indicators. -/
theorem integral_uncovered {μ : Measure (Disorder n)} [IsProbabilityMeasure μ] {R : Disorder n → Finset (Fin n)}
    (hR : ∀ x, MeasurableSet {ω | x ∈ R ω}) (Q : Finset (Fin n)) :
    Integrable (fun ω => (uncovered (R ω) Q : ℝ)) μ ∧
      ∫ ω, (uncovered (R ω) Q : ℝ) ∂μ = ∑ x ∈ Q, μ.real {ω | x ∈ R ω}ᶜ := by
  have e (x : Fin n) : (fun ω => if x ∈ R ω then (0 : ℝ) else 1) = {ω | x ∈ R ω}ᶜ.indicator fun _ => 1 := by
    funext ω
    by_cases h : x ∈ R ω <;> simp [h]
  have hi (x : Fin n) : Integrable (fun ω => if x ∈ R ω then (0 : ℝ) else 1) μ := by
    rw [e]; exact (integrable_const _).indicator (hR x).compl
  simp only [uncovered_eq_sum]
  refine ⟨integrable_finsetSum _ fun x _ => hi x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hi x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [e, integral_indicator_const _ (hR x).compl, smul_eq_mul, mul_one]

/-- `E[Y_n | E] = E Y_n`, line 1602: `Y_n = |Q \ 𝓡_n^int|` is independent of `E`. -/
theorem cond_integral_inside_eq (hB : CoverCondition γ α c B) {D : Finset (Fin n)}
    (hE : MeasurableSet[coordSigma (insideCoords D)ᶜ] E) (h0 : disorderMeasure n E ≠ 0) (Q : Finset (Fin n)) :
    ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂(disorderMeasure n)[|E] =
      ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂disorderMeasure n := by
  have := cond_isProbabilityMeasure h0
  obtain ⟨h1, h2⟩ := indepSet_mem_coveredInside hB hE
  have h3 (x : Fin n) : MeasurableSet {ω | x ∈ coveredInside B D ω} := disorderSigma_le D _ (h1 x)
  rw [(integral_uncovered h3 Q).2, (integral_uncovered h3 Q).2]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact cond_real_eq_of_indepSet (measurableSet_of_coordSigma hE) (h3 x).compl h0
    (h2 _ (@MeasurableSet.compl _ _ (disorderSigma D) (h1 x)))

theorem measurableSet_intrusion (hB : CoverCondition γ α c B) (D Q : Finset (Fin n)) :
    MeasurableSet (intrusion B D Q) := by
  have e : intrusion B D Q = ⋃ x ∈ Q, {ω | x ∈ coveredSites B ω} \ {ω | x ∈ coveredInside B D ω} := by
    ext ω
    simp only [intrusion, Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_diff, exists_prop]
  rw [e]
  refine Finset.measurableSet_biUnion _ fun x _ => (measurableSet_mem_coveredSites hB.measurableSet_event x).diff ?_
  exact disorderSigma_le D _
    ((indepSet_mem_coveredInside hB (@MeasurableSet.empty _ (coordSigma (insideCoords D)ᶜ))).1 x)

/-- Part of lines 1598-1608, the first two inequalities, lines 1599-1606, for any event `E` of positive probability that uses no coordinate
inside `D` and any `Q ⊆ D`: `E[ℓ_n(D) | E] ≥ E ℓ_n([1,n]) - |[1,n] \ Q| - n P(X_n | E)`. -/
theorem le_cond_integral_uncovered (hB : CoverCondition γ α c B) {D Q : Finset (Fin n)} (hQ : Q ⊆ D)
    (hE : MeasurableSet[coordSigma (insideCoords D)ᶜ] E) (h0 : disorderMeasure n E ≠ 0) :
    ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - (Qᶜ.card : ℝ) -
        n * ((disorderMeasure n)[|E]).real (intrusion B D Q) ≤
      ∫ ω, (uncovered (coveredSites B ω) D : ℝ) ∂(disorderMeasure n)[|E] := by
  have := cond_isProbabilityMeasure h0
  have hm := measurableSet_mem_coveredSites hB.measurableSet_event
  have h3 (x : Fin n) : MeasurableSet {ω | x ∈ coveredInside B D ω} :=
    disorderSigma_le D _ ((indepSet_mem_coveredInside hB hE).1 x)
  have hX := measurableSet_intrusion hB D Q
  have hi : Integrable (fun ω => (n : ℝ) * (intrusion B D Q).indicator (fun _ => (1 : ℝ)) ω) (disorderMeasure n)[|E] :=
    ((integrable_const _).indicator hX).const_mul _
  have h1 : ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂(disorderMeasure n)[|E] -
      n * ((disorderMeasure n)[|E]).real (intrusion B D Q) ≤
        ∫ ω, (uncovered (coveredSites B ω) D : ℝ) ∂(disorderMeasure n)[|E] := by
    have e : n * ((disorderMeasure n)[|E]).real (intrusion B D Q) =
        ∫ ω, (n : ℝ) * (intrusion B D Q).indicator (fun _ => (1 : ℝ)) ω ∂(disorderMeasure n)[|E] := by
      rw [integral_const_mul, integral_indicator_const _ hX, smul_eq_mul, mul_one]
    rw [e, ← integral_sub (integral_uncovered h3 Q).1 hi]
    refine integral_mono ((integral_uncovered h3 Q).1.sub hi) (integral_uncovered hm D).1 fun ω => ?_
    obtain ⟨h4, h5, h6⟩ := uncovered_eq_of_not_intrusion (B := B) D Q ω
    have h7 : (uncovered (coveredSites B ω) Q : ℝ) ≤ uncovered (coveredSites B ω) D := by
      exact_mod_cast uncovered_mono hQ
    have h8 : (uncovered (coveredInside B D ω) Q : ℝ) ≤ n := by exact_mod_cast h6
    by_cases hω : ω ∈ intrusion B D Q
    · simp only [Set.indicator_of_mem hω, mul_one]
      linarith [(Nat.cast_nonneg (uncovered (coveredSites B ω) D) : (0 : ℝ) ≤ _)]
    · simp only [Set.indicator_of_notMem hω, mul_zero, sub_zero]
      rw [← h4 hω]; exact h7
  have h2 : ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - (Qᶜ.card : ℝ) ≤
      ∫ ω, (uncovered (coveredInside B D ω) Q : ℝ) ∂disorderMeasure n := by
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
  rw [cond_integral_inside_eq hB hE h0] at h1
  linarith

/-- Lines 1610-1620, for any event `E` of positive probability on which `C_n ≥ (1/2) e^{g ℓ_n(D)}` almost surely
(this premise is (4.28), lines 1539-1562, with `g = c|log γ|/2`): Jensen's inequality under the conditional law gives
`E C_n^p ≥ 2^{-p} P(E) exp(p g E[ℓ_n(D) | E])`. The integral of `C_n^p` is a lower integral; `C_n` need not be measurable. -/
theorem jensen_lintegral_rpow (hB : ∀ I, MeasurableSet (B I)) (hE : MeasurableSet E)
    (h0 : disorderMeasure n E ≠ 0) {D : Finset (Fin n)} {g p : ℝ} (hp : 0 < p) {Cn : Disorder n → ℝ≥0∞}
    (hf : ∀ᵐ ω ∂disorderMeasure n, ω ∈ E →
      ENNReal.ofReal (1 / 2 * Real.exp (g * uncovered (coveredSites B ω) D)) ≤ Cn ω) :
    ENNReal.ofReal ((1 / 2) ^ p * (disorderMeasure n).real E *
        Real.exp (p * g * ∫ ω, (uncovered (coveredSites B ω) D : ℝ) ∂(disorderMeasure n)[|E])) ≤
      ∫⁻ ω, Cn ω ^ p ∂disorderMeasure n := by
  have := cond_isProbabilityMeasure h0
  have hm := measurableSet_mem_coveredSites hB
  set ℓ : Disorder n → ℝ := fun ω => (uncovered (coveredSites B ω) D : ℝ) with hℓ
  have hℓm : Measurable ℓ := measurable_uncovered hB D
  have hℓb (ω) : |p * g * ℓ ω| ≤ |p * g| * n := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 ((uncovered_le_card _ _).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
  have hei : Integrable (fun ω => Real.exp (p * g * ℓ ω)) (disorderMeasure n)[|E] := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hℓm.const_mul _)).aestronglyMeasurable
      (Real.exp (|p * g| * n)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hℓb ω))
  have hJ : Real.exp (p * g * ∫ ω, ℓ ω ∂(disorderMeasure n)[|E]) ≤
      ∫ ω, Real.exp (p * g * ℓ ω) ∂(disorderMeasure n)[|E] := by
    have := convexOn_exp.map_integral_le (μ := (disorderMeasure n)[|E]) (f := fun ω => p * g * ℓ ω)
      Real.continuous_exp.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      ((integral_uncovered hm D).1.const_mul _) hei
    rwa [integral_const_mul] at this
  have hE' : 0 < (disorderMeasure n).real E := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h2 : (disorderMeasure n).real E * ∫ ω, Real.exp (p * g * ℓ ω) ∂(disorderMeasure n)[|E] =
      ∫ ω in E, Real.exp (p * g * ℓ ω) ∂disorderMeasure n := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc]
    rw [← measureReal_def, mul_inv_cancel₀ hE'.ne', one_mul]
  have hei' : IntegrableOn (fun ω => Real.exp (p * g * ℓ ω)) E (disorderMeasure n) := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hℓm.const_mul _)).aestronglyMeasurable
      (Real.exp (|p * g| * n)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hℓb ω))
  calc _ ≤ ENNReal.ofReal ((1 / 2) ^ p * ∫ ω in E, Real.exp (p * g * ℓ ω) ∂disorderMeasure n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← h2, mul_assoc]
        gcongr
    _ = ∫⁻ ω in E, ENNReal.ofReal (1 / 2 * Real.exp (g * ℓ ω)) ^ p ∂disorderMeasure n := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hei'.const_mul _)
          (Filter.Eventually.of_forall fun ω => by positivity)]
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        ring_nf
    _ ≤ ∫⁻ ω in E, Cn ω ^ p ∂disorderMeasure n := by
        refine lintegral_mono_ae ((ae_restrict_iff' hE).2 ?_)
        filter_upwards [hf] with ω hω hωE
        exact ENNReal.rpow_le_rpow (hω hωE) hp.le
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Lines 1610-1636 with the passage to norms, lines 1621-1634: a bound for `E C_n^q`, `q = p` for `p < ∞` and `q = 1` for `p = ∞`, gives the bound
for `‖C_n‖_{L^p}`; for `p = ∞` because `‖C_n‖_∞ ≥ ‖C_n‖_1`. If `C_n` is not a.e. measurable the norm is `∞` by definition. -/
theorem le_eLpNorm_of_le_lintegral {Cn : Disorder n → ℝ≥0∞} {p : ℝ≥0∞} (hp : 0 < p) {a : ℝ}
    (h1 : p = ∞ → ENNReal.ofReal (Real.exp a) ≤ ∫⁻ ω, Cn ω ∂disorderMeasure n)
    (h2 : p ≠ ∞ → ENNReal.ofReal (Real.exp (p.toReal * a)) ≤ ∫⁻ ω, Cn ω ^ p.toReal ∂disorderMeasure n) :
    ENNReal.ofReal (Real.exp a) ≤ eLpNorm Cn p (disorderMeasure n) := by
  by_cases hm : AEStronglyMeasurable Cn (disorderMeasure n)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]; exact le_top
  rw [eLpNorm, ite_eq_left hm, ite_eq_right hp.ne']
  split_ifs with h
  · refine (h1 h).trans ?_
    calc _ ≤ ∫⁻ _ω, eLpNormEssSup Cn (disorderMeasure n) ∂disorderMeasure n :=
          lintegral_mono_ae (ENNReal.ae_le_essSup Cn)
      _ = _ := by simp
  · have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' h
    rw [eLpNorm', one_div]
    refine (ENNReal.le_rpow_inv_iff hq).2 (le_trans (le_of_eq ?_) (h2 h))
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]

end SpinCorrelations
