module

public import SpinCorrelations.Lib.Prob.EffFieldLaw
public import SpinCorrelations.Lib.Prob.DisjointBlocks
public import SpinCorrelations.Lib.Prob.ConeVolume
public import SpinCorrelations.Definitions

/-! # The laws of the parameters `v`, `t` of a word in the chain -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory Set

/-- The coordinates of the disorder that enter `v` (six for each `j`) and `t` (one). -/
def paramCoord {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) : (Fin m × Fin 6) ⊕ Unit → Fin n ⊕ Interval n
  | Sum.inl (j, 0) => Sum.inl ⟨a + 5 + 4 * j, by unfold wordLen at h; omega⟩
  | Sum.inl (j, 1) => Sum.inr (Interval.ofStartLen (a + 5 + 4 * j) 1 one_pos (by unfold wordLen at h; omega))
  | Sum.inl (j, 2) => Sum.inl ⟨a + 6 + 4 * j, by unfold wordLen at h; omega⟩
  | Sum.inl (j, 3) => Sum.inr (Interval.ofStartLen (a + 6 + 4 * j) 1 one_pos (by unfold wordLen at h; omega))
  | Sum.inl (j, 4) => Sum.inr (Interval.ofStartLen (a + 4 + 4 * j) 2 two_pos (by unfold wordLen at h; omega))
  | Sum.inl (j, 5) => Sum.inr (Interval.ofStartLen (a + 6 + 4 * j) 2 two_pos (by unfold wordLen at h; omega))
  | Sum.inr () => Sum.inr (Interval.ofStartLen a (wordLen m) (by unfold wordLen; omega) h)

theorem ofStartLen_inj {n x k x' k' : ℕ} {hk hk'} {h h'}
    (e : Interval.ofStartLen (n := n) x k hk h = Interval.ofStartLen x' k' hk' h') : x = x' ∧ k = k' := by
  have h1 := congrArg (fun I : Interval n => (I.first : ℕ)) e
  have h2 := congrArg (fun I : Interval n => (I.last : ℕ)) e
  simp only [Interval.ofStartLen] at h1 h2
  omega

theorem paramCoord_injective {n : ℕ} (m a : ℕ) (h : a + wordLen m ≤ n) : Function.Injective (paramCoord m a h) := by
  have hk : 10 ≤ wordLen m := by unfold wordLen; omega
  rintro (⟨j, i⟩ | ⟨⟩) (⟨j', i'⟩ | ⟨⟩) e
  · fin_cases i <;> fin_cases i' <;>
      simp only [paramCoord, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.mk.injEq] at e <;>
      first
      | (exfalso; have := ofStartLen_inj e; omega)
      | (exfalso; omega)
      | (have := ofStartLen_inj e; have hj : j = j' := Fin.ext (by omega); subst hj; rfl)
      | (have hj : j = j' := Fin.ext (by omega); subst hj; rfl)
  · fin_cases i <;> simp only [paramCoord, Sum.inr.injEq, reduceCtorEq] at e <;>
      (exfalso; have := ofStartLen_inj e; omega)
  · fin_cases i' <;> simp only [paramCoord, Sum.inr.injEq, reduceCtorEq] at e <;>
      (exfalso; have := ofStartLen_inj e; omega)
  · rfl

/-- `v` as a function of these coordinates. It does not involve `n` or the position. -/
noncomputable def effFieldOf (γ : ℝ) (m : ℕ) (x : Fin m × Fin 6 → unitInterval) : Fin m → ℝ := fun j =>
  ((x (j, 0) : ℝ) + γ * x (j, 1)) - (x (j, 2) + γ * x (j, 3)) - γ ^ 2 * x (j, 4) - γ ^ 2 * x (j, 5)

theorem measurable_effFieldOf (γ : ℝ) (m : ℕ) : Measurable (effFieldOf γ m) := by
  unfold effFieldOf; fun_prop

theorem effField_eq_effFieldOf {n : ℕ} (γ : ℝ) (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) :
    effField γ ω m a h = effFieldOf γ m fun k => ω (paramCoord m a h (Sum.inl k)) := rfl

/-- `|v_j| ≤ 1 + γ + 2γ² ≤ 2`. -/
theorem abs_effFieldOf_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) (x : Fin m × Fin 6 → unitInterval) (j : Fin m) :
    |effFieldOf γ m x j| ≤ 2 := by
  have h2 : 0 ≤ γ ^ 2 := by positivity
  have h3 : γ ^ 2 ≤ 1 / 64 := by nlinarith
  have b : ∀ (u : unitInterval) (c : ℝ), 0 ≤ c → 0 ≤ c * (u : ℝ) ∧ c * u ≤ c := fun u c hc =>
    ⟨mul_nonneg hc u.2.1, mul_le_of_le_one_right hc u.2.2⟩
  have h0 := (x (j, 0)).2; have h2' := (x (j, 2)).2
  have := b (x (j, 1)) γ hγ; have := b (x (j, 3)) γ hγ; have := b (x (j, 4)) _ h2; have := b (x (j, 5)) _ h2
  unfold effFieldOf
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h2'.1, h2'.2]

/-- The law of the word parameters is the same for all chains and positions. -/
theorem map_effField_eq {n : ℕ} (γ : ℝ) (m a : ℕ) (h : a + wordLen m ≤ n) :
    (disorderMeasure n).map (fun ω => effField γ ω m a h) =
      (Measure.pi fun _ : Fin m × Fin 6 => (volume : Measure unitInterval)).map (effFieldOf γ m) := by
  have hi := (iIndepFun_coords n).precomp ((paramCoord_injective m a h).comp Sum.inl_injective)
  have hmX : ∀ k : Fin m × Fin 6, Measurable fun ω : Disorder n => ω (paramCoord m a h (Sum.inl k)) := fun k => by
    fun_prop
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun k => (hmX k).aemeasurable).1 hi
  have h2 : ∀ i : Fin n ⊕ Interval n, (disorderMeasure n).map (fun ω => ω i) = volume := fun i =>
    (measurePreserving_eval (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval)) i).map_eq
  simp only [h2] at h1
  rw [← h1, Measure.map_map (measurable_effFieldOf γ m) (Measurable.of_eval hmX)]
  rfl

/-- Lines 922-923. `v` uses amplitudes of intervals of length 1 and 2 only, so `t = γ^k ξ_I` is independent of
`v`; `t` is uniform on `[0, γ^k]` (law `ampScaled`), hence almost surely positive, and bounded. -/
theorem word_parameters_indep {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (m a : ℕ) (h : a + wordLen m ≤ n) :
    IndepFun (fun ω : Disorder n => effField γ ω m a h) (fun ω => γ ^ wordLen m * wordAmplitude ω m a h)
        (disorderMeasure n) ∧
      (disorderMeasure n).map (fun ω => γ ^ wordLen m * wordAmplitude ω m a h) =
        Measure.map (fun u : unitInterval => γ ^ wordLen m * (u : ℝ)) volume ∧
      (∀ᵐ t ∂Measure.map (fun u : unitInterval => γ ^ wordLen m * (u : ℝ)) volume, 0 < t) ∧
      ∀ᵐ t ∂Measure.map (fun u : unitInterval => γ ^ wordLen m * (u : ℝ)) volume, t ≤ γ ^ wordLen m := by
  have hk : 0 < γ ^ wordLen m := by positivity
  have hmu : Measurable fun u : unitInterval => γ ^ wordLen m * (u : ℝ) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hi := (iIndepFun_coords n).precomp (paramCoord_injective m a h)
    have h1 := hi.indepFun_finset (Finset.univ.image Sum.inl) {Sum.inr ()} (by simp) fun k => by fun_prop
    have h2 := h1.comp
      (φ := fun x : ↥(Finset.univ.image Sum.inl : Finset ((Fin m × Fin 6) ⊕ Unit)) → unitInterval =>
        effFieldOf γ m fun k => x ⟨Sum.inl k, by simp⟩)
      (ψ := fun x : ↥({Sum.inr ()} : Finset ((Fin m × Fin 6) ⊕ Unit)) → unitInterval =>
        γ ^ wordLen m * (x ⟨Sum.inr (), by simp⟩ : ℝ))
      ((measurable_effFieldOf γ m).comp (by fun_prop)) (by fun_prop)
    exact h2
  · have h2 := (measurePreserving_eval (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval))
      (paramCoord m a h (Sum.inr ()))).map_eq
    exact (congrArg (Measure.map fun u : unitInterval => γ ^ wordLen m * (u : ℝ)) h2.symm).trans
      (Measure.map_map hmu (measurable_pi_apply _)) |>.symm
  · rw [ae_map_iff hmu.aemeasurable measurableSet_Ioi]
    have : ∀ᵐ u : unitInterval, u ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with u hu
    exact mul_pos hk (lt_of_le_of_ne u.2.1 fun h => hu (Subtype.ext h.symm))
  · rw [ae_map_iff hmu.aemeasurable measurableSet_Iic]
    exact Filter.Eventually.of_forall fun u => mul_le_of_le_one_right hk.le u.2.2

/-- A product of laws with densities has the product density. -/
theorem pi_withDensity_eq {m : ℕ} {f : Fin m → ℝ → ENNReal} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (f i))] :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (f i)) =
      (volume : Measure (Fin m → ℝ)).withDensity fun v => ∏ i, f i (v i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi, lintegral_pi_prod _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Exchange of the average over a parameter and the integral over a set. -/
theorem lintegral_mixture {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ] {ν : Measure β}
    [SFinite ν] {g : α × β → ENNReal} (hg : Measurable g) (S : Set α) :
    ∫⁻ v in S, ∫⁻ ξ, g (v, ξ) ∂ν ∂μ = ∫⁻ ξ, ∫⁻ v in S, g (v, ξ) ∂μ ∂ν :=
  lintegral_lintegral_swap (f := fun v ξ => g (v, ξ)) hg.aemeasurable

/-- The density of `v`: the average over the amplitudes of the product of the shifted triangular densities. -/
noncomputable def effDensity (γ : ℝ) (m : ℕ) (v : Fin m → ℝ) : ENNReal :=
  ∫⁻ ξ, ∏ j, ENNReal.ofReal (1 - |v j - effShift γ ξ m 0 (le_of_eq (Nat.zero_add _)) j|) ∂ampLaw (wordLen m)

theorem measurable_effShift {n : ℕ} (γ : ℝ) (m a : ℕ) (h : a + wordLen m ≤ n) (j : Fin m) :
    Measurable fun ξ : Interval n → unitInterval => effShift γ ξ m a h j := by
  unfold effShift
  refine (measurable_effField γ m a h j).comp (Measurable.of_eval fun i => ?_)
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- Line 922. For `0 < γ ≤ 1/8` the law of `v` has the density `effDensity`, the average over the `ξ` of the
conditional densities; it is at most one, at least `2^{-m}` for `‖v‖ ≤ 1/4`, and `‖v‖ ≤ 2` almost surely. -/
theorem effField_density {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    Measurable (effDensity γ m) ∧
      (Measure.pi fun _ : Fin m × Fin 6 => (volume : Measure unitInterval)).map (effFieldOf γ m) =
        volume.withDensity (effDensity γ m) ∧
      (∀ v, effDensity γ m v ≤ 1) ∧
      (∀ v : Fin m → ℝ, ‖v‖ ≤ 1 / 4 → ENNReal.ofReal ((1 / 2) ^ m) ≤ effDensity γ m v) ∧
      ∀ᵐ v ∂(Measure.pi fun _ : Fin m × Fin 6 => (volume : Measure unitInterval)).map (effFieldOf γ m), ‖v‖ ≤ 2 := by
  have h0 : 0 + wordLen m ≤ wordLen m := le_of_eq (Nat.zero_add _)
  have hc : ∀ ξ (j : Fin m), |effShift γ ξ m 0 h0 j| ≤ 1 / 4 := fun ξ j =>
    ((abs_effShift_le hγ.le hγ8 ξ m 0 h0 j).1.trans (abs_effShift_le hγ.le hγ8 ξ m 0 h0 j).2).trans (by norm_num)
  have hjoint : Measurable fun p : (Fin m → ℝ) × (Interval (wordLen m) → unitInterval) =>
      ∏ j, ENNReal.ofReal (1 - |p.1 j - effShift γ p.2 m 0 h0 j|) := by
    refine Finset.measurable_fun_prod _ fun j _ => Measurable.ennreal_ofReal (measurable_const.sub
      (continuous_abs.measurable.comp (Measurable.sub (by fun_prop) ((measurable_effShift γ m 0 h0 j).comp measurable_snd))))
  have hfm : Measurable (effDensity γ m) := hjoint.lintegral_prod_right'
  refine ⟨hfm, ?_, fun v => ?_, fun v hv => ?_, ?_⟩
  · rw [← map_effField_eq γ m 0 h0]
    have hmE : Measurable fun ω : Disorder (wordLen m) => effField γ ω m 0 h0 :=
      Measurable.of_eval fun j => measurable_effField γ m 0 h0 j
    ext S hS
    rw [Measure.map_apply hmE hS, disorderMeasure_apply (hmE hS), withDensity_apply _ hS]
    refine Eq.trans ?_ (lintegral_mixture hjoint S).symm
    refine lintegral_congr fun ξ => ?_
    have hme : Measurable fun h : Fin (wordLen m) → unitInterval => effField γ (Sum.elim h ξ : Disorder _) m 0 h0 :=
      hmE.comp (Measurable.of_eval fun i => by
        cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    have h1 := (map_effField hγ.le hγ8 ξ m 0 h0).1
    have h2 : ∀ j : Fin m, triangular.map (fun u => u + effShift γ ξ m 0 h0 j) =
        volume.withDensity fun u => ENNReal.ofReal (1 - |u - effShift γ ξ m 0 h0 j|) := fun j => (shifted_density (hc ξ j)).1
    have : ∀ j : Fin m, SigmaFinite ((volume : Measure ℝ).withDensity fun u =>
        ENNReal.ofReal (1 - |u - effShift γ ξ m 0 h0 j|)) := fun j => by
      rw [← h2 j]
      infer_instance
    simp_rw [h2] at h1
    rw [pi_withDensity_eq (f := fun j u => ENNReal.ofReal (1 - |u - effShift γ ξ m 0 h0 j|)) fun j => by fun_prop] at h1
    have h3 := congrArg (fun μ : Measure (Fin m → ℝ) => μ S) h1
    simp only [Measure.map_apply hme hS, withDensity_apply _ hS] at h3
    exact h3
  · unfold effDensity
    refine (lintegral_mono (g := fun _ => 1) fun ξ => ?_).trans (by simp)
    exact Finset.prod_le_one fun j _ => (shifted_density (hc ξ j)).2.1 (v j)
  · unfold effDensity
    refine le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal ((1 / 2) ^ m)) fun ξ => ?_)
    calc ENNReal.ofReal ((1 / 2) ^ m) = ∏ _j : Fin m, ENNReal.ofReal (1 / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]
      _ ≤ _ := Finset.prod_le_prod fun j _ => (shifted_density (hc ξ j)).2.2 (v j) (by
          have := (norm_le_pi_norm v j).trans hv
          rwa [Real.norm_eq_abs, abs_le] at this)
  · rw [ae_map_iff (measurable_effFieldOf γ m).aemeasurable (measurableSet_le measurable_norm measurable_const)]
    exact Filter.Eventually.of_forall fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j => abs_effFieldOf_le hγ.le hγ8 m x j

/-- The laws of `v` and `t` satisfy the hypotheses of Proposition 2.2. -/
theorem isAdmissibleLaw_word {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (m : ℕ) :
    IsAdmissibleLaw ((Measure.pi fun _ : Fin m × Fin 6 => (volume : Measure unitInterval)).map (effFieldOf γ m))
      (Measure.map (fun u : unitInterval => γ ^ wordLen m * (u : ℝ)) volume) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := effField_density hγ hγ8 m
  obtain ⟨-, -, h6, h7⟩ := word_parameters_indep (n := wordLen m) hγ m 0 (le_of_eq (Nat.zero_add _))
  refine ⟨⟨2, h5⟩, ⟨effDensity γ m, h1, h2, ⟨1, ?_⟩, 1 / 4, (1 / 2) ^ m, by norm_num, by positivity, ?_⟩, h6, ⟨_, h7⟩⟩
  · exact Filter.Eventually.of_forall fun v => by rw [ENNReal.ofReal_one]; exact h3 v
  · exact Filter.Eventually.of_forall fun v hv => h4 v hv.le

end SpinCorrelations

end
