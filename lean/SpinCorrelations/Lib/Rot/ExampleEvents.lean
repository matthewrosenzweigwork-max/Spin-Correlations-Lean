module

public import SpinCorrelations.Lib.Prob.WordEvent
public import SpinCorrelations.Lib.Prob.DisjointBlocks
public import SpinCorrelations.Lib.Prob.BadEvent
public import SpinCorrelations.Lib.Chain.Example
public import SpinCorrelations.Lib.Rot.Cover

/-! The events of the example: independence, and the probability that one of them occurs (lines 1218-1220, 1256-1257). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory

/-- One of `M` independent events of probability at least `p` occurs with probability at least `1 - (1-p)^M`. -/
theorem prob_iUnion_ge_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {E : Fin M → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E P) {p : ℝ} (hp : ∀ i, p ≤ P.real (E i)) :
    1 - (1 - p) ^ M ≤ P.real (⋃ i, E i) := by
  have h1 : P (⋂ i, (E i)ᶜ) = ∏ i, P (E i)ᶜ := by
    refine ((iIndepSet_iff_iIndep _ _).1 hi).meas_iInter fun i => ?_
    exact MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  have h2 : P.real (⋂ i, (E i)ᶜ) ≤ (1 - p) ^ M := by
    have h3 : P.real (⋂ i, (E i)ᶜ) = ∏ i, P.real (E i)ᶜ := by simp only [measureReal_def, h1, ENNReal.toReal_prod]
    rw [h3]
    calc ∏ i, P.real (E i)ᶜ ≤ ∏ _i : Fin M, (1 - p) := Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) fun i _ => by
          rw [probReal_compl_eq_one_sub (hE i)]; linarith [hp i]
      _ = (1 - p) ^ M := by simp
  have h4 : P.real (⋃ i, E i) = 1 - P.real (⋂ i, (E i)ᶜ) := by
    rw [← Set.compl_iUnion, probReal_compl_eq_one_sub (MeasurableSet.iUnion hE)]; ring
  linarith

variable {n : ℕ}

theorem sites_ofStartLen_eq_block {a ℓ : ℕ} (hℓ : 0 < ℓ) (h : a + ℓ ≤ n) : (Interval.ofStartLen a ℓ hℓ h).sites = block n a ℓ := by
  ext x
  rw [Interval.mem_sites, mem_block]
  simp only [Interval.ofStartLen]
  omega

/-- The event on one word depends only on the disorder in its interval. -/
theorem measurableSet_oneWordEvent (γ : ℝ) {m a : ℕ} (h : a + wordLen m ≤ n) (w : ℝ) :
    MeasurableSet[disorderSigma (block n a (wordLen m))] (oneWordEvent γ m a h w) := by
  have hk : 0 < wordLen m := by unfold wordLen; omega
  have hS := sites_ofStartLen_eq_block hk h
  have h1 : Measurable[disorderSigma (block n a (wordLen m))] fun ω : Disorder n => wordAmplitude ω m a h :=
    Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le (Interval.ofStartLen a (wordLen m) hk h) hS.le le_rfl))
  have h2 : ∀ j, Measurable[disorderSigma (block n a (wordLen m))] fun ω : Disorder n => effField γ ω m a h j := fun j => by
    have h3 := measurable_effField_disorderSigma γ m (Interval.ofStartLen a (wordLen m) hk h) (Interval.len_ofStartLen hk h) h j
    rw [hS] at h3
    exact h3
  have h4 : oneWordEvent γ m a h w = {ω : Disorder n | 1 / 2 ≤ wordAmplitude ω m a h} ∩ ⋂ j, {ω | |effField γ ω m a h j| ≤ w} := by
    ext ω; simp [oneWordEvent]
  rw [h4]
  exact @MeasurableSet.inter _ (disorderSigma (block n a (wordLen m))) _ _ (@measurableSet_le _ _ _ _ _ (disorderSigma (block n a (wordLen m))) _ _ _ _ _ (@measurable_const _ _ _ (disorderSigma (block n a (wordLen m))) _) h1)
    (@MeasurableSet.iInter _ _ (disorderSigma (block n a (wordLen m))) _ _ fun j =>
      @measurableSet_le _ _ _ _ _ (disorderSigma (block n a (wordLen m))) _ _ _ _ _ (continuous_abs.measurable.comp (h2 j)) (@measurable_const _ _ _ (disorderSigma (block n a (wordLen m))) _))

/-- The event `{ξ_{I_i} ≥ 1/2, |v_j| ≤ qγ^k/(4m)}` on the `i`-th interval of the example. -/
def exampleEvent (n m d : ℕ) (γ q : ℝ) (i : Fin (exampleCount n m d)) : Set (Disorder n) :=
  {ω | ∃ h : i * (wordLen m + d) + wordLen m ≤ n, ω ∈ oneWordEvent γ m (i * (wordLen m + d)) h (q * γ ^ wordLen m / (4 * m))}

/-- Lines 1218-1220: these events are independent, each of probability at least `p_q = ½(qγ^k/(4m))^m`; so one of the `M` events occurs
with probability at least `1 - (1-p_q)^M` (lines 1256-1257). -/
theorem exampleEvent_indep {γ q : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hq : 0 < q) (hq8 : q < 1 / 8) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    iIndepSet (exampleEvent n m d γ q) (disorderMeasure n) ∧
      (∀ i : Fin (exampleCount n m d), MeasurableSet (exampleEvent n m d γ q i) ∧ 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m ≤ (disorderMeasure n).real (exampleEvent n m d γ q i)) ∧
      1 - (1 - 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m) ^ exampleCount n m d ≤ (disorderMeasure n).real (⋃ i, exampleEvent n m d γ q i) := by
  obtain ⟨h1, h2, -⟩ := example_intervals (n := n) hd hm hmd
  have e : ∀ i : Fin (exampleCount n m d), exampleEvent n m d γ q i = oneWordEvent γ m (i * (wordLen m + d)) (h1 i) (q * γ ^ wordLen m / (4 * m)) := fun i => by
    ext ω; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h1 i, h⟩⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hg : γ ^ wordLen m ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hg0 := pow_pos hγ (wordLen m)
  have hw0 : 0 ≤ q * γ ^ wordLen m / (4 * m) := by positivity
  have hw : q * γ ^ wordLen m / (4 * m) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hq8.le hg hg0.le (by norm_num)
    linarith
  have hE : ∀ i : Fin (exampleCount n m d), MeasurableSet[disorderSigma (block n (i * (wordLen m + d)) (wordLen m))] (exampleEvent n m d γ q i) := fun i => by
    rw [e i]; exact measurableSet_oneWordEvent γ (h1 i) _
  have hE' : ∀ i : Fin (exampleCount n m d), MeasurableSet (exampleEvent n m d γ q i) := fun i => disorderSigma_le _ _ (hE i)
  have hi : iIndepSet (exampleEvent n m d γ q) (disorderMeasure n) := iIndepSet_of_disorderSigma (fun i j hij => h2 i j hij) hE
  have hp : ∀ i : Fin (exampleCount n m d), 1 / 2 * (q * γ ^ wordLen m / (4 * m)) ^ m ≤ (disorderMeasure n).real (exampleEvent n m d γ q i) := fun i => by
    rw [e i]; exact half_mul_pow_le_prob_oneWordEvent hγ.le hγ8 m _ (h1 i) hw0 hw
  exact ⟨hi, fun i => ⟨hE' i, hp i⟩, prob_iUnion_ge_of_indep hE' hi hp⟩

end SpinCorrelations

end
