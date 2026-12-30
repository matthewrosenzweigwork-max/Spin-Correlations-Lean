module

public import SpinCorrelations.Lib.Prob.DisorderLaw

/-! # The effective fields given the amplitudes: independence, densities, probability of the field event -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set ProbabilityTheory

/-- The part of `v_j` that comes from the amplitudes: `v_j = h_{a_j} - h_{a_j+1} + effShift` (lines 676, 681-683). -/
noncomputable def effShift {n : ℕ} (γ : ℝ) (ξ : Interval n → unitInterval) (m a : ℕ)
    (h : a + wordLen m ≤ n) (j : Fin m) : ℝ :=
  effField γ (Sum.elim 0 ξ : Disorder n) m a h j

/-- The position `a_j` of the letter `s_j`, and the next one (line 663). -/
def plusSite {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) (j : Fin m) : Fin n :=
  ⟨a + 5 + 4 * j, by unfold wordLen at h; omega⟩

/-- The position `a_j + 1` of the letter `-s_j` (line 663). -/
def minusSite {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) (j : Fin m) : Fin n :=
  ⟨a + 6 + 4 * j, by unfold wordLen at h; omega⟩

theorem effField_eq_add_shift {n : ℕ} (γ : ℝ) (h : Fin n → unitInterval) (ξ : Interval n → unitInterval)
    (m a : ℕ) (hf : a + wordLen m ≤ n) (j : Fin m) :
    effField γ (Sum.elim h ξ : Disorder n) m a hf j =
      ((h (plusSite m a hf j) : ℝ) - h (minusSite m a hf j)) + effShift γ ξ m a hf j := by
  simp only [effShift, effField, siteField, bondCoupling, field, amplitude, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Set.Icc.coe_zero, plusSite, minusSite]
  ring

/-- The shift is at most `γ + 2γ² ≤ 5/32 < 1/4` (line 682). -/
theorem abs_effShift_le {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (ξ : Interval n → unitInterval)
    (m a : ℕ) (hf : a + wordLen m ≤ n) (j : Fin m) :
    |effShift γ ξ m a hf j| ≤ γ + 2 * γ ^ 2 ∧ γ + 2 * γ ^ 2 ≤ 5 / 32 := by
  constructor
  · simp only [effShift, effField, siteField, bondCoupling, field, amplitude, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Set.Icc.coe_zero]
    set x₁ := ξ (Interval.ofStartLen (a + 5 + 4 * j) 1 _ _)
    set x₂ := ξ (Interval.ofStartLen (a + 6 + 4 * j) 1 _ _)
    set x₃ := ξ (Interval.ofStartLen (a + 4 + 4 * j) 2 _ _)
    set x₄ := ξ (Interval.ofStartLen (a + 6 + 4 * j) 2 _ _)
    have h2 : 0 ≤ γ ^ 2 := by positivity
    have b : ∀ x : unitInterval, ∀ c : ℝ, 0 ≤ c → 0 ≤ c * (x : ℝ) ∧ c * x ≤ c := fun x c hc =>
      ⟨mul_nonneg hc x.2.1, mul_le_of_le_one_right hc x.2.2⟩
    have := b x₁ γ hγ; have := b x₂ γ hγ; have := b x₃ _ h2; have := b x₄ _ h2
    rw [abs_le]; constructor <;> linarith
  · nlinarith

section Families

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A finite family of word positions whose intervals are pairwise disjoint: `m i ` letters pairs, `a i` sites to
the left. -/
def DisjointPlaces (m a : ι → ℕ) : Prop :=
  Pairwise fun i i' => a i + wordLen (m i) ≤ a i' ∨ a i' + wordLen (m i') ≤ a i

omit [Fintype ι] in
theorem injective_sites {m a : ι → ℕ} (hd : DisjointPlaces m a) (hf : ∀ i, a i + wordLen (m i) ≤ n) :
    Function.Injective (Sum.elim (fun k : Σ i, Fin (m i) => plusSite (m k.1) (a k.1) (hf k.1) k.2)
      (fun k : Σ i, Fin (m i) => minusSite (m k.1) (a k.1) (hf k.1) k.2)) := by
  have key : ∀ (i i' : ι) (j : Fin (m i)) (j' : Fin (m i')) (e e' : ℕ), e ≤ 1 → e' ≤ 1 →
      a i + 5 + 4 * (j : ℕ) + e = a i' + 5 + 4 * (j' : ℕ) + e' →
        (⟨i, j⟩ : Σ i, Fin (m i)) = ⟨i', j'⟩ ∧ e = e' := by
    intro i i' j j' e e' he he' h
    have h1 := j.isLt; have h2 := j'.isLt
    by_cases hii : i = i'
    · subst hii
      have : j = j' := Fin.ext (by omega)
      subst this; exact ⟨rfl, by omega⟩
    · have := hd hii
      simp only [wordLen] at this
      omega
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, plusSite, minusSite, Fin.mk.injEq] at h
  · rw [(key i i' j j' 0 0 (by omega) (by omega) (by omega)).1]
  · have := (key i i' j j' 0 1 (by omega) (by omega) (by omega)).2; omega
  · have := (key i i' j j' 1 0 (by omega) (by omega) (by omega)).2; omega
  · rw [(key i i' j j' 1 1 (by omega) (by omega) (by omega)).1]

/-- Given the amplitudes `ξ`, the parameters `v_j` of words on pairwise disjoint intervals are all independent,
and each is a difference of two independent uniform variables, shifted by `effShift` (lines 679-683, 694). -/
theorem map_effField_family (γ : ℝ) (ξ : Interval n → unitInterval) {m a : ι → ℕ}
    (hd : DisjointPlaces m a) (hf : ∀ i, a i + wordLen (m i) ≤ n) :
    (fieldLaw n).map (fun h (k : Σ i, Fin (m i)) =>
        effField γ (Sum.elim h ξ : Disorder n) (m k.1) (a k.1) (hf k.1) k.2) =
      Measure.pi fun k : Σ i, Fin (m i) =>
        triangular.map (fun u => u + effShift γ ξ (m k.1) (a k.1) (hf k.1) k.2) := by
  rw [← map_sub_fields (injective_sites hd hf)]
  simp_rw [effField_eq_add_shift]

/-- Lines 679-683. For `0 ≤ γ ≤ 1/8`: given the amplitudes `ξ`, the `v_j` of one word are independent, each
is the difference of two independent uniform variables (law `triangular`, see `map_sub_uniform`) shifted by a number
of modulus at most `γ + 2γ² ≤ 5/32 < 1/4`. -/
theorem map_effField {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (ξ : Interval n → unitInterval) (m a : ℕ)
    (hf : a + wordLen m ≤ n) :
    (fieldLaw n).map (fun h => effField γ (Sum.elim h ξ : Disorder n) m a hf) =
        Measure.pi (fun j => triangular.map (fun u => u + effShift γ ξ m a hf j)) ∧
      ∀ j, |effShift γ ξ m a hf j| ≤ γ + 2 * γ ^ 2 ∧ γ + 2 * γ ^ 2 ≤ 5 / 32 := by
  refine ⟨?_, abs_effShift_le hγ hγ8 ξ m a hf⟩
  have hinj : Function.Injective (Sum.elim (plusSite m a hf) (minusSite m a hf)) := by
    rintro (j | j) (j' | j') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, plusSite, minusSite, Fin.mk.injEq] at h
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  rw [← map_sub_fields hinj]
  congr 1
  funext h j
  exact effField_eq_add_shift ..

end Families

/-- Lines 683-685. A triangular variable shifted by `|c| ≤ 1/4` has a density that is at most one
everywhere and at least `1/2` on `[-1/4, 1/4]`. -/
theorem shifted_density {c : ℝ} (hc : |c| ≤ 1 / 4) :
    triangular.map (fun u => u + c) = volume.withDensity (fun u => ENNReal.ofReal (1 - |u - c|)) ∧
      (∀ u, ENNReal.ofReal (1 - |u - c|) ≤ 1) ∧
        ∀ u ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 - |u - c|) := by
  refine ⟨map_add_triangular c, fun u => ?_, fun u hu => ENNReal.ofReal_le_ofReal ?_⟩
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (u - c)])
  · have h1 : |u - c| ≤ |u| + |c| := abs_sub u c
    have h2 : |u| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
    linarith

/-- The probability that such a variable has modulus at most `w ≤ 1/4` lies between `w` and `2w`. -/
theorem shifted_interval_bounds {c w : ℝ} (hc : |c| ≤ 1 / 4) (hw : w ≤ 1 / 4) :
    ENNReal.ofReal w ≤ triangular.map (fun u => u + c) {u | |u| ≤ w} ∧
      triangular.map (fun u => u + c) {u | |u| ≤ w} ≤ ENNReal.ofReal (2 * w) := by
  obtain ⟨h1, h2, h3⟩ := shifted_density hc
  have e : {u : ℝ | |u| ≤ w} = Icc (-w) w := by ext u; exact abs_le (a := u) (b := w)
  have hv : volume (Icc (-w) w) = ENNReal.ofReal (2 * w) := by rw [Real.volume_Icc]; congr 1; ring
  rw [e, h1, withDensity_apply _ measurableSet_Icc]
  constructor
  · calc ENNReal.ofReal w = ENNReal.ofReal (1 / 2) * volume (Icc (-w) w) := by
          rw [hv, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = ∫⁻ _ in Icc (-w) w, ENNReal.ofReal (1 / 2) := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun u hu =>
          h3 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · calc _ ≤ ∫⁻ _ in Icc (-w) w, (1 : ENNReal) := lintegral_mono fun u => h2 u
      _ = _ := by rw [setLIntegral_const, one_mul, hv]

/-- The field event of several words, `|v_j| ≤ w_i` for all `j` and all words `i`. -/
def fieldEvent {n : ℕ} {ι : Type*} (γ : ℝ) (m a : ι → ℕ) (hf : ∀ i, a i + wordLen (m i) ≤ n) (w : ι → ℝ) :
    Set (Disorder n) :=
  {ω | ∀ i, ∀ j, |effField γ ω (m i) (a i) (hf i) j| ≤ w i}

theorem measurable_effField {n : ℕ} (γ : ℝ) (m a : ℕ) (h : a + wordLen m ≤ n) (j : Fin m) :
    Measurable fun ω : Disorder n => effField γ ω m a h j := by
  unfold effField siteField bondCoupling field amplitude
  fun_prop

theorem measurableSet_fieldEvent {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ) (m a : ι → ℕ)
    (hf : ∀ i, a i + wordLen (m i) ≤ n) (w : ι → ℝ) : MeasurableSet (fieldEvent γ m a hf w) := by
  unfold fieldEvent
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_effField γ _ _ (hf i) j)) measurable_const

/-- Lines 694-695 (with the upper bound used at 1657). For words on pairwise disjoint intervals the
conditional probability of `{|v_j| ≤ w_i}` for all of them is at least the product of the `w_i^{m_i}`, and at most the
product of the `(2w_i)^{m_i}`, for `0 ≤ w_i ≤ 1/4`. -/
theorem fieldEvent_bounds {n : ℕ} {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (ξ : Interval n → unitInterval) {m a : ι → ℕ} (hd : DisjointPlaces m a)
    (hf : ∀ i, a i + wordLen (m i) ≤ n) {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 1 / 4) :
    ENNReal.ofReal (∏ i, w i ^ m i) ≤ fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} ∧
      fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} ≤
        ENNReal.ofReal (∏ i, (2 * w i) ^ m i) := by
  have hm : Measurable fun (h : Fin n → unitInterval) (k : Σ i, Fin (m i)) =>
      effField γ (Sum.elim h ξ : Disorder n) (m k.1) (a k.1) (hf k.1) k.2 := by
    refine Measurable.of_eval fun k => (measurable_effField γ _ _ (hf k.1) k.2).comp ?_
    refine Measurable.of_eval fun i => ?_
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hS : MeasurableSet (univ.pi fun k : Σ i, Fin (m i) => {u : ℝ | |u| ≤ w k.1}) :=
    MeasurableSet.univ_pi fun k => measurableSet_le continuous_abs.measurable measurable_const
  have e : {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} =
      (fun (h : Fin n → unitInterval) (k : Σ i, Fin (m i)) =>
        effField γ (Sum.elim h ξ : Disorder n) (m k.1) (a k.1) (hf k.1) k.2) ⁻¹'
        (univ.pi fun k : Σ i, Fin (m i) => {u : ℝ | |u| ≤ w k.1}) := by
    ext h; simp [fieldEvent, Sigma.forall]
  have hc := fun k : Σ i, Fin (m i) => shifted_interval_bounds (w := w k.1)
    (((abs_effShift_le hγ hγ8 ξ _ _ (hf k.1) k.2).1.trans
      (abs_effShift_le hγ hγ8 ξ _ _ (hf k.1) k.2).2).trans (by norm_num)) (hw k.1)
  have hp : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ENNReal.ofReal (∏ i, f i ^ m i) =
      ∏ k : Σ i, Fin (m i), ENNReal.ofReal (f k.1) := by
    intro f h0
    rw [Fintype.prod_sigma, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (h0 i) _]
    exact Finset.prod_congr rfl fun i _ => by simp [ENNReal.ofReal_pow (h0 i)]
  rw [e, ← Measure.map_apply hm hS, map_effField_family γ ξ hd hf, Measure.pi_pi, hp w hw0,
    hp _ fun i => mul_nonneg zero_le_two (hw0 i)]
  exact ⟨Finset.prod_le_prod fun k _ => (hc k).1, Finset.prod_le_prod fun k _ => (hc k).2⟩

/-- Lines 685-693. For one word: given the amplitudes, `|v_j| ≤ w` for all `j` has conditional probability
at least `w^m` (and at most `(2w)^m`) for `0 ≤ w ≤ 1/4`; the paper takes `w = qT/(4m)` with `0 < q < 1/4`,
`T = γ^{k_m} ≤ 1`. -/
theorem fieldEvent_one_bounds {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (ξ : Interval n → unitInterval) (m a : ℕ) (hf : a + wordLen m ≤ n) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ≤ 1 / 4) :
    ENNReal.ofReal (w ^ m) ≤ fieldLaw n {h | ∀ j, |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ w} ∧
      fieldLaw n {h | ∀ j, |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ w} ≤
        ENNReal.ofReal ((2 * w) ^ m) := by
  have := fieldEvent_bounds hγ hγ8 ξ (ι := Unit) (m := fun _ => m) (a := fun _ => a) (w := fun _ => w)
    (fun i i' h => absurd rfl h) (fun _ => hf) (fun _ => hw0) fun _ => hw
  simpa [fieldEvent] using this

end SpinCorrelations

end
