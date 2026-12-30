module

public import SpinCorrelations.Lib.Prob.EffFieldLaw
public import SpinCorrelations.Definitions

/-! # Probabilities of the events used for one word and for two words -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set ProbabilityTheory

theorem volume_unitInterval_between {b c : ℝ} (hb : 0 ≤ b) (hc : c ≤ 1) :
    (volume : Measure unitInterval) {u | b ≤ (u : ℝ) ∧ (u : ℝ) ≤ c} = ENNReal.ofReal (c - b) := by
  have hm : MeasurableSet (Icc b c) := measurableSet_Icc
  have := unitInterval.measurePreserving_subtypeVal.measure_preimage hm.nullMeasurableSet
  rw [Measure.restrict_apply hm, inter_eq_left.2 (Icc_subset_Icc hb hc), Real.volume_Icc] at this
  exact this

/-- Finitely many different amplitudes in prescribed ranges `[b_k, c_k] ⊆ [0,1]`. -/
theorem ampLaw_ranges {n : ℕ} {κ : Type*} [Fintype κ] {s : κ → Interval n} (hs : Function.Injective s)
    {b c : κ → ℝ} (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, c k ≤ 1) :
    ampLaw n {ξ | ∀ k, b k ≤ (ξ (s k) : ℝ) ∧ (ξ (s k) : ℝ) ≤ c k} = ∏ k, ENNReal.ofReal (c k - b k) := by
  have hX : iIndepFun (fun (I : Interval n) (ξ : Interval n → unitInterval) => ξ I) (ampLaw n) :=
    iIndepFun_pi (X := fun _ (u : unitInterval) => u) fun _ => aemeasurable_id
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (s k)).aemeasurable).1 (hX.precomp hs)
  have h2 : ∀ k, (ampLaw n).map (fun ξ => ξ (s k)) = volume := fun k =>
    (measurePreserving_eval (fun _ : Interval n => (volume : Measure unitInterval)) (s k)).map_eq
  simp only [h2] at h1
  have hS : MeasurableSet (univ.pi fun k => {u : unitInterval | b k ≤ (u : ℝ) ∧ (u : ℝ) ≤ c k}) :=
    MeasurableSet.univ_pi fun k => (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have e : {ξ : Interval n → unitInterval | ∀ k, b k ≤ (ξ (s k) : ℝ) ∧ (ξ (s k) : ℝ) ≤ c k} =
      (fun ξ k => ξ (s k)) ⁻¹' (univ.pi fun k => {u : unitInterval | b k ≤ (u : ℝ) ∧ (u : ℝ) ≤ c k}) := by
    ext ξ; simp
  rw [e, ← Measure.map_apply (by fun_prop) hS, h1, Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ => volume_unitInterval_between (hb k) (hc k)

/-- Fields of disjoint words in small windows, and different amplitudes in prescribed ranges: the probability is
between the product of the lengths times `∏ w_i^{m_i}` and the same with `2w_i`. The amplitudes of the ranges may enter
the `v_j`; the bound is uniform in them (lines 737, 1337). -/
theorem prob_fields_and_ranges {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ8 : γ ≤ 1 / 8) {m a : ι → ℕ} (hd : DisjointPlaces m a) (hf : ∀ i, a i + wordLen (m i) ≤ n)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 1 / 4) {s : κ → Interval n}
    (hs : Function.Injective s) {b c : κ → ℝ} (hb : ∀ k, 0 ≤ b k) (hbc : ∀ k, b k ≤ c k) (hc : ∀ k, c k ≤ 1) :
    (∏ k, (c k - b k)) * ∏ i, w i ^ m i ≤ (disorderMeasure n).real
        (fieldEvent γ m a hf w ∩ {ω | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k}) ∧
      (disorderMeasure n).real
        (fieldEvent γ m a hf w ∩ {ω | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k}) ≤
        (∏ k, (c k - b k)) * ∏ i, (2 * w i) ^ m i := by
  set A : Set (Interval n → unitInterval) := {ξ | ∀ k, b k ≤ (ξ (s k) : ℝ) ∧ (ξ (s k) : ℝ) ≤ c k} with hA
  have hAm : MeasurableSet A := by
    simp only [hA, ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    have hk : Measurable fun ξ : Interval n → unitInterval => (ξ (s k) : ℝ) := by fun_prop
    exact (measurableSet_le measurable_const hk).inter (measurableSet_le hk measurable_const)
  have hE := measurableSet_fieldEvent γ m a hf w
  have hAp : ampLaw n A = ENNReal.ofReal (∏ k, (c k - b k)) := by
    rw [hA, ampLaw_ranges hs hb hc, ENNReal.ofReal_prod_of_nonneg fun k _ => sub_nonneg.2 (hbc k)]
  have h1 := mul_ampLaw_le hE hAm fun ξ _ => (fieldEvent_bounds hγ hγ8 ξ hd hf hw0 hw).1
  have h2 := le_mul_ampLaw hE hAm fun ξ _ => (fieldEvent_bounds hγ hγ8 ξ hd hf hw0 hw).2
  have e : (ampVec ⁻¹' A : Set (Disorder n)) =
      {ω | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k} := rfl
  have p1 : 0 ≤ ∏ i, w i ^ m i := Finset.prod_nonneg fun i _ => pow_nonneg (hw0 i) _
  have p2 : 0 ≤ ∏ i, (2 * w i) ^ m i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (mul_nonneg zero_le_two (hw0 i)) _
  have p3 : 0 ≤ ∏ k, (c k - b k) := Finset.prod_nonneg fun k _ => sub_nonneg.2 (hbc k)
  rw [e, hAp, ← ENNReal.ofReal_mul p1] at h1
  rw [e, hAp, ← ENNReal.ofReal_mul p2] at h2
  rw [mul_comm] at h1 h2 ⊢
  constructor
  · rw [mul_comm] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1
  · rw [mul_comm (∏ k, _)]
    rw [mul_comm] at h2
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg p2 p3) h2

/-- The event for one word at `a`: `ξ_I ≥ 1/2` and `|v_j| ≤ w` for all `j` (lines 730-731). -/
def oneWordEvent {n : ℕ} (γ : ℝ) (m a : ℕ) (h : a + wordLen m ≤ n) (w : ℝ) : Set (Disorder n) :=
  {ω | 1 / 2 ≤ wordAmplitude ω m a h ∧ ∀ j, |effField γ ω m a h j| ≤ w}

/-- The probability part of lines 737-741 and 758-767: `P(ξ_I ≥ 1/2, |v_j| ≤ w) ≥ ½ w^m`, `0 ≤ w ≤ 1/4`. -/
theorem half_mul_pow_le_prob_oneWordEvent {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (m a : ℕ)
    (h : a + wordLen m ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4) :
    1 / 2 * w ^ m ≤ (disorderMeasure n).real (oneWordEvent γ m a h w) := by
  have h1 := (prob_fields_and_ranges hγ hγ8 (ι := Unit) (κ := Unit) (m := fun _ => m) (a := fun _ => a)
    (fun i i' h => absurd rfl h) (fun _ => h) (fun _ => hw0) (fun _ => hw)
    (s := fun _ => Interval.ofStartLen a (wordLen m) (by unfold wordLen; omega) h)
    (fun _ _ _ => rfl) (b := fun _ => 1 / 2) (c := fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num) fun _ => le_rfl).1
  refine le_trans (le_of_eq ?_) (h1.trans (measureReal_mono ?_))
  · simp; norm_num
  · rintro ω ⟨h2, h3⟩
    exact ⟨(h3 ()).1, fun j => h2 () j⟩

/-- The event for two words, starting at `a` and `a + r`: the ranges (4.6) for `ξ_{I_L}`, `ξ_{I_R}` and `ξ_F`,
`F` the hull, and `|v_j| ≤ w` on both words (lines 1330-1336). -/
def twoWordEvent {n : ℕ} (γ : ℝ) (m a r : ℕ) (h : a + (wordLen m + r) ≤ n) (w : ℝ) : Set (Disorder n) :=
  {ω | (3 / 4 ≤ wordAmplitude ω m a (by omega) ∧
      (1 / 4 ≤ wordAmplitude ω m (a + r) (by omega) ∧ wordAmplitude ω m (a + r) (by omega) ≤ 3 / 8) ∧
      1 / 2 ≤ amplitude ω (Interval.ofStartLen a (wordLen m + r) (by unfold wordLen; omega) h)) ∧
    (∀ j, |effField γ ω m a (by omega) j| ≤ w) ∧ ∀ j, |effField γ ω m (a + r) (by omega) j| ≤ w}

theorem measurableSet_twoWordEvent {n : ℕ} (γ : ℝ) (m a r : ℕ) (h : a + (wordLen m + r) ≤ n) (w : ℝ) :
    MeasurableSet (twoWordEvent γ m a r h w) := by
  have hA : ∀ I : Interval n, Measurable fun ω : Disorder n => amplitude ω I := fun I => by
    unfold amplitude; fun_prop
  have hv : ∀ (a : ℕ) (h : a + wordLen m ≤ n),
      MeasurableSet {ω : Disorder n | ∀ j, |effField γ ω m a h j| ≤ w} := fun a h => by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_effField γ _ _ h j)) measurable_const
  exact ((measurableSet_le measurable_const (hA _)).inter (((measurableSet_le measurable_const (hA _)).inter
    (measurableSet_le (hA _) measurable_const)).inter (measurableSet_le measurable_const (hA _)))).inter
      ((hv _ _).inter (hv _ _))

/-- Lines 1330-1343 (and 285-287, 682-684). Let the second word start `r ≥ k_m` sites after
the first. The three amplitudes in (4.6) are different coordinates, and conditionally on all amplitudes the
two field restrictions are independent, with probabilities between `w^m` and `(2w)^m`. Hence for `0 ≤ w ≤ 1/4`
`2^{-6} w^{2m} ≤ P ≤ 2^{-6} (2w)^{2m}`, `2^{-6} = (1/4)(1/8)(1/2)`. -/
theorem prob_twoWordEvent {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) {m a r : ℕ}
    (hr : wordLen m ≤ r) (h : a + (wordLen m + r) ≤ n) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 4) :
    (2 : ℝ)⁻¹ ^ 6 * w ^ (2 * m) ≤ (disorderMeasure n).real (twoWordEvent γ m a r h w) ∧
      (disorderMeasure n).real (twoWordEvent γ m a r h w) ≤ (2 : ℝ)⁻¹ ^ 6 * (2 * w) ^ (2 * m) := by
  have hk : 0 < wordLen m := by unfold wordLen; omega
  set s : Fin 3 → Interval n := ![Interval.ofStartLen a (wordLen m) hk (by omega),
    Interval.ofStartLen (a + r) (wordLen m) hk (by omega),
    Interval.ofStartLen a (wordLen m + r) (by omega) h] with hsdef
  have hinj : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hsdef, Interval.ofStartLen, Interval.ext_iff, Fin.ext_iff] at hij ⊢ <;> omega
  have hd : DisjointPlaces (fun _ : Fin 2 => m) ![a, a + r] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hf : ∀ i : Fin 2, (![a, a + r] : Fin 2 → ℕ) i + wordLen m ≤ n := by
    intro i; fin_cases i <;> simp <;> omega
  have key := prob_fields_and_ranges hγ hγ8 hd hf (w := fun _ => w) (fun _ => hw0) (fun _ => hw) hinj
    (b := ![3 / 4, 1 / 4, 1 / 2]) (c := ![1, 3 / 8, 1])
    (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    (by intro k; fin_cases k <;> norm_num)
  have hset : fieldEvent γ (fun _ : Fin 2 => m) ![a, a + r] hf (fun _ => w) ∩
      {ω | ∀ k, (![3 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) k ≤ amplitude ω (s k) ∧
        amplitude ω (s k) ≤ (![1, 3 / 8, 1] : Fin 3 → ℝ) k} = twoWordEvent γ m a r h w := by
    have hle : ∀ (ω : Disorder n) (I : Interval n), amplitude ω I ≤ 1 := fun ω I => (ω (Sum.inr I)).2.2
    ext ω
    simp only [fieldEvent, twoWordEvent, mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_succ, hsdef,
      wordAmplitude]
    simp [hle]
    tauto
  rw [hset] at key
  have e1 : ∏ k, ((![1, 3 / 8, 1] : Fin 3 → ℝ) k - (![3 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) k) =
      (2 : ℝ)⁻¹ ^ 6 := by simp [Fin.prod_univ_succ]; norm_num
  have e2 : ∀ x : ℝ, ∏ _i : Fin 2, x ^ m = x ^ (2 * m) := fun x => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [e1, e2, e2] at key
  exact key

end SpinCorrelations

end
