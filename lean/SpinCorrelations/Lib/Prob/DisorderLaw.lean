module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.Triangular
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

/-! # The disorder as a pair (fields, amplitudes), and the law of the effective fields given the amplitudes

"Conditionally on the `ξ`'s" (line 679) means: for every value `ξ` of the amplitudes, under the product law
`fieldLaw n` of the fields. `disorderMeasure_apply` integrates over the amplitudes. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set ProbabilityTheory

/-- The law of the fields: independent, uniform on `[0,1]`. The name is not in the paper. -/
noncomputable def fieldLaw (n : ℕ) : Measure (Fin n → unitInterval) := Measure.pi fun _ => volume

/-- The law of the amplitudes: independent, uniform on `[0,1]`. The name is not in the paper. -/
noncomputable def ampLaw (n : ℕ) : Measure (Interval n → unitInterval) := Measure.pi fun _ => volume

instance (n : ℕ) : IsProbabilityMeasure (fieldLaw n) := by unfold fieldLaw; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (ampLaw n) := by unfold ampLaw; infer_instance

/-- The amplitudes `ξ` of a realization. The name is not in the paper. -/
def ampVec {n : ℕ} (ω : Disorder n) : Interval n → unitInterval := fun I => ω (Sum.inr I)

theorem measurable_ampVec (n : ℕ) : Measurable (ampVec (n := n)) := by unfold ampVec; fun_prop

/-- The disorder is the pair of independent families (amplitudes, fields). -/
theorem measurePreserving_sumElim (n : ℕ) :
    MeasurePreserving (fun p : (Interval n → unitInterval) × (Fin n → unitInterval) =>
      (Sum.elim p.2 p.1 : Disorder n)) ((ampLaw n).prod (fieldLaw n)) (disorderMeasure n) := by
  have h := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ Interval n => (volume : Measure unitInterval))
  exact h.comp Measure.measurePreserving_swap

/-- Condition on the `ξ`'s, then integrate (line 737). -/
theorem disorderMeasure_apply {n : ℕ} {E : Set (Disorder n)} (hE : MeasurableSet E) :
    disorderMeasure n E = ∫⁻ ξ, fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ E} ∂ampLaw n := by
  rw [← (measurePreserving_sumElim n).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply ((measurePreserving_sumElim n).measurable hE)]
  rfl

/-- The law of the amplitudes is the marginal law. -/
theorem ampLaw_apply {n : ℕ} {A : Set (Interval n → unitInterval)} (hA : MeasurableSet A) :
    disorderMeasure n (ampVec ⁻¹' A) = ampLaw n A := by
  have hm := measurable_ampVec n
  rw [disorderMeasure_apply (hm hA)]
  have : ∀ ξ : Interval n → unitInterval, fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈
      ampVec ⁻¹' A} = A.indicator 1 ξ := by
    intro ξ
    have h' : ∀ h : Fin n → unitInterval, ampVec (Sum.elim h ξ : Disorder n) = ξ := fun _ => rfl
    by_cases h : ξ ∈ A <;> simp [h', h]
  simp_rw [this]
  exact lintegral_indicator_one hA

/-- If the conditional probability of `E` given the amplitudes is at least `p` whenever they lie in `A`, then
`P(E ∩ {ξ ∈ A}) ≥ p P(A)`. -/
theorem mul_ampLaw_le {n : ℕ} {E : Set (Disorder n)} (hE : MeasurableSet E)
    {A : Set (Interval n → unitInterval)} (hA : MeasurableSet A) {p : ENNReal}
    (h : ∀ ξ ∈ A, p ≤ fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ E}) :
    p * ampLaw n A ≤ disorderMeasure n (E ∩ ampVec ⁻¹' A) := by
  have hm := measurable_ampVec n
  rw [disorderMeasure_apply (hE.inter (hm hA)), ← lintegral_indicator_const hA]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ A
  · rw [indicator_of_mem hξ]
    refine (h ξ hξ).trans (measure_mono ?_)
    intro x hx; exact ⟨hx, hξ⟩
  · rw [indicator_of_notMem hξ]; exact zero_le

/-- If the conditional probability of `E` given the amplitudes is at most `p` whenever they lie in `A`, then
`P(E ∩ {ξ ∈ A}) ≤ p P(A)`. -/
theorem le_mul_ampLaw {n : ℕ} {E : Set (Disorder n)} (hE : MeasurableSet E)
    {A : Set (Interval n → unitInterval)} (hA : MeasurableSet A) {p : ENNReal}
    (h : ∀ ξ ∈ A, fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ E} ≤ p) :
    disorderMeasure n (E ∩ ampVec ⁻¹' A) ≤ p * ampLaw n A := by
  have hm := measurable_ampVec n
  rw [disorderMeasure_apply (hE.inter (hm hA)), ← lintegral_indicator_const hA]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ A
  · rw [indicator_of_mem hξ]
    refine (measure_mono ?_).trans (h ξ hξ)
    intro x hx; exact hx.1
  · have : {h : Fin n → unitInterval | (Sum.elim h ξ : Disorder n) ∈ E ∩ ampVec ⁻¹' A} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hξ hx.2
    rw [this, measure_empty]; exact zero_le

/-- Differences over disjoint pairs of fields are independent, each a shifted triangular variable. -/
theorem map_sub_fields {n : ℕ} {κ : Type*} [Fintype κ] {p q : κ → Fin n}
    (hinj : Function.Injective (Sum.elim p q)) (c : κ → ℝ) :
    (fieldLaw n).map (fun h k => ((h (p k) : ℝ) - h (q k)) + c k) =
      Measure.pi fun k => triangular.map (fun u => u + c k) := by
  have hX : iIndepFun (fun (i : Fin n) (h : Fin n → unitInterval) => (h i : ℝ)) (fieldLaw n) :=
    iIndepFun_pi (X := fun _ (u : unitInterval) => (u : ℝ)) fun _ => measurable_subtypeVal.aemeasurable
  have hmX : ∀ i : Fin n, Measurable fun h : Fin n → unitInterval => (h i : ℝ) := fun i => by fun_prop
  have hY : iIndepFun (fun (i : κ ⊕ κ) (h : Fin n → unitInterval) => (h (Sum.elim p q i) : ℝ))
      (fieldLaw n) := hX.precomp hinj
  have hlaw : ∀ i : Fin n, (fieldLaw n).map (fun h => (h i : ℝ)) = volume.restrict (Icc 0 1) := fun i =>
    (unitInterval.measurePreserving_subtypeVal.comp
      (measurePreserving_eval (fun _ : Fin n => (volume : Measure unitInterval)) i)).map_eq
  set Z : κ → (Fin n → unitInterval) → ℝ := fun k h => ((h (p k) : ℝ) - h (q k)) + c k with hZ
  have hmZ : ∀ k, Measurable (Z k) := fun k => by fun_prop
  -- independence over the disjoint pairs
  have hind : iIndepFun Z (fieldLaw n) := by
    rw [iIndepFun_iff_iIndep]
    have hB := hY.iIndep_blockSigma (B := fun k : κ => ({Sum.inl k, Sum.inr k} : Set (κ ⊕ κ)))
      (fun _ _ _ => hmX _) (fun j k hjk => by
        simp [Function.onFun, Set.disjoint_left, hjk])
    refine iIndep_of_iIndep_of_le hB fun k => ?_
    refine Measurable.comap_le ?_
    have h1 := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (i : κ ⊕ κ) (h : Fin n → unitInterval) => (h (Sum.elim p q i) : ℝ))
      (show Sum.inl k ∈ ({Sum.inl k, Sum.inr k} : Set (κ ⊕ κ)) by simp)
    have h2 := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (i : κ ⊕ κ) (h : Fin n → unitInterval) => (h (Sum.elim p q i) : ℝ))
      (show Sum.inr k ∈ ({Sum.inl k, Sum.inr k} : Set (κ ⊕ κ)) by simp)
    exact (h1.sub h2).add_const (c k)
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k => (hmZ k).aemeasurable).1 hind]
  congr 1
  funext k
  -- the law of one difference
  have hne : p k ≠ q k := fun h => by simpa using @hinj (Sum.inl k) (Sum.inr k) h
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map (hmX (p k)).aemeasurable
    (hmX (q k)).aemeasurable).1 (hX.indepFun hne)
  rw [hlaw, hlaw] at hpair
  rw [← map_sub_uniform, ← hpair, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end SpinCorrelations

end
