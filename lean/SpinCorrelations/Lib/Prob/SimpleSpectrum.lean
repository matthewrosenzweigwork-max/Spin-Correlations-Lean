module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FieldEvent
public import SpinCorrelations.Lib.Prob.DisorderLaw
public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant

/-! # Almost sure simplicity of the spectrum, for every interaction -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set Matrix

theorem hasSimpleSpectrum_of_discr_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : A.discr ≠ 0) : HasSimpleSpectrum A :=
  Polynomial.nodup_roots (Matrix.discr_ne_zero_iff.1 h)

/-- Along a real-affine family of matrices the discriminant is nonzero almost everywhere for a product of atomless
measures, if it is nonzero at one point: it is a polynomial in the parameters. -/
theorem ae_discr_ne_zero_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : κ → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (M : Matrix ι ι ℂ) (L : (κ → ℝ) →ₗ[ℝ] Matrix ι ι ℂ) {x₀ : κ → ℝ} (h₀ : (M + L x₀).discr ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, (M + L x).discr ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ →ₗ[ℝ] ℝ, f (M + L x₀).discr ≠ 0 := by
    by_cases h : (M + L x₀).discr.re = 0
    · exact ⟨Complex.imLm, fun h' => h₀ (Complex.ext h h')⟩
    · exact ⟨Complex.reLm, h⟩
  obtain ⟨p, hp⟩ := Matrix.exists_eval_eq_linearMap_discr M L f
  have hp0 : p ≠ 0 := fun h => hf (by rw [← hp x₀, h, map_zero])
  have := MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ p hp0
  refine measure_mono_null (fun x hx => ?_) this
  have hx' : (M + L x).discr = 0 := not_not.1 hx
  change MvPolynomial.eval x p = 0
  rw [hp, hx', map_zero]

/-- The Hamiltonian as a linear function of real fields and amplitudes. -/
noncomputable def hamLin (W : Interaction) (γ : ℝ) (n : ℕ) : ((Fin n ⊕ Interval n) → ℝ) →ₗ[ℝ] Op n where
  toFun u := ∑ x, (u (.inl x) : ℂ) • pauliZ x +
    ∑ I : Interval n, ((γ ^ I.len * u (.inr I) : ℝ) : ℂ) • I.place (W I.len)
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
    · rw [← Complex.coe_smul c, smul_smul, Complex.ofReal_mul]
    · rw [← Complex.coe_smul c, smul_smul, ← Complex.ofReal_mul]; congr 2; ring

theorem hamiltonian_eq_hamLin (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    hamiltonian W γ ω = hamLin W γ n fun i => (ω i : ℝ) := rfl

/-- The law of the disorder, as a measure on real vectors, is the product of the laws on `[0,1]`. -/
theorem measurePreserving_disorder_coe (n : ℕ) :
    MeasurePreserving (fun (ω : Disorder n) i => (ω i : ℝ)) (disorderMeasure n)
      (Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)) :=
  measurePreserving_pi _ _ fun _ => unitInterval.measurePreserving_subtypeVal

/-- At `h_x = 2^x` and vanishing amplitudes the discriminant does not vanish: the signed sums of powers of two are
distinct (lines 706-714). -/
theorem discr_hamLin_ne_zero (W : Interaction) (γ : ℝ) (n : ℕ) :
    (hamLin W γ n (Sum.elim (fun x => 1 * 2 ^ ((x : ℕ) + 1)) 0)).discr ≠ 0 := by
  have e : hamLin W γ n (Sum.elim (fun x => 1 * 2 ^ ((x : ℕ) + 1)) 0) =
      diagonal fun σ : Config n => ((∑ x : Fin n, (1 : ℝ) * 2 ^ ((x : ℕ) + 1) * spin (σ x) : ℝ) : ℂ) := by
    ext σ τ
    by_cases h : σ = τ
    · subst h; simp [hamLin, pauliZ, Matrix.sum_apply]
    · simp [hamLin, pauliZ, Matrix.sum_apply, h]
  rw [e, Matrix.discr_diagonal_ne_zero_iff]
  intro σ τ h
  by_contra hne
  have h1 := four_mul_le_abs_energy_sub (M := 1) zero_le_one hne
  rw [Complex.ofReal_injective h, sub_self, abs_zero] at h1
  norm_num at h1

/-- Lines 705-717, with the amplitudes as further variables: the discriminant of `H_n` is a polynomial in the `h_x` and
the `ξ_I`; it does not vanish at `h_x = 2^x`, `ξ = 0`, so its zero set is Lebesgue null. No hypothesis on `W` is
needed. (The paper fixes `ξ` and takes `h_x = M 2^x`, `M` large.) -/
theorem ae_hasSimpleSpectrum_aux (W : Interaction) (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian W γ ω) := by
  have h := ae_discr_ne_zero_affine (fun _ : Fin n ⊕ Interval n => (volume : Measure ℝ).restrict (Icc 0 1)) 0
    (hamLin W γ n) (by rw [zero_add]; exact discr_hamLin_ne_zero W γ n)
  rw [← (measurePreserving_disorder_coe n).map_eq] at h
  filter_upwards [ae_of_ae_map (measurePreserving_disorder_coe n).aemeasurable h] with ω hω
  exact hasSimpleSpectrum_of_discr_ne_zero (by rwa [zero_add] at hω)

/-- Scaling: `c A` has the discriminant zero only if `A` has, for `c ≠ 0`. -/
theorem discr_smul_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : A.discr ≠ 0) : (c • A).discr ≠ 0 := by
  rw [Matrix.discr_ne_zero_iff] at h ⊢
  have e : (c • A).charpoly = Polynomial.C (c ^ Fintype.card ι) *
      A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
    have h1 : A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) =
        ((Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)).mapMatrix (charmatrix A)).det := by
      rw [← RingHom.map_det]; rfl
    have h2 : charmatrix (c • A) = Polynomial.C c •
        (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X)).mapMatrix (charmatrix A) := by
      ext1 i j
      have hcc : (Polynomial.C c * Polynomial.C c⁻¹ : Polynomial ℂ) = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]
      by_cases hij : i = j
      · subst hij
        simp [mul_sub, ← mul_assoc, hcc]
      · simp [hij]
    rw [h1, Matrix.charpoly, h2, Matrix.det_smul, Polynomial.C_pow]
  rw [e]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (pow_ne_zero _ hc).isUnit) ?_
  have h3 := IsCoprime.map h (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X))
  have hu : IsUnit (Polynomial.C c⁻¹ : Polynomial ℂ) := Polynomial.isUnit_C.2 (inv_ne_zero hc).isUnit
  rw [Polynomial.Separable, Polynomial.derivative_comp]
  simpa using (isCoprime_mul_unit_left_right hu _ _).2 h3

/-- Lines 705-707 and 714-716. Fix the amplitudes, or any real numbers `ξ_I`. At `h_x = M 2^x` the
discriminant of `H_n` is nonzero, and the spectrum therefore simple, for all sufficiently large `M`. By scaling this
is the statement that the discriminant is nonzero for a small multiple of the interaction. -/
theorem eventually_discr_ne_zero (W : Interaction) (γ : ℝ) (n : ℕ) (ξ : Interval n → ℝ) :
    ∀ᶠ M : ℝ in Filter.atTop, (hamLin W γ n (Sum.elim (fun x => M * 2 ^ ((x : ℕ) + 1)) ξ)).discr ≠ 0 := by
  set D := hamLin W γ n (Sum.elim (fun x => 1 * 2 ^ ((x : ℕ) + 1)) 0) with hD
  set L : (Unit → ℝ) →ₗ[ℝ] Op n :=
    (LinearMap.proj () : (Unit → ℝ) →ₗ[ℝ] ℝ).smulRight (hamLin W γ n (Sum.elim 0 ξ)) with hL
  have hL' : ∀ ε : ℝ, L (fun _ => ε) = ε • hamLin W γ n (Sum.elim 0 ξ) := fun ε => rfl
  have h0 : (D + L fun _ => 0).discr ≠ 0 := by
    rw [hL', zero_smul, add_zero]; exact discr_hamLin_ne_zero W γ n
  obtain ⟨f, hf⟩ : ∃ f : ℂ →ₗ[ℝ] ℝ, f (D + L fun _ => 0).discr ≠ 0 := by
    by_cases h : (D + L fun _ => 0).discr.re = 0
    · exact ⟨Complex.imLm, fun h' => h0 (Complex.ext h h')⟩
    · exact ⟨Complex.reLm, h⟩
  obtain ⟨p, hp⟩ := Matrix.exists_eval_eq_linearMap_discr D L f
  have hcont : Continuous fun ε : ℝ => MvPolynomial.eval (fun _ : Unit => ε) p :=
    p.continuous_eval.comp (continuous_pi fun _ => continuous_id)
  have hev : ∀ᶠ ε in nhds (0 : ℝ), MvPolynomial.eval (fun _ : Unit => ε) p ≠ 0 :=
    hcont.continuousAt.eventually_ne (by rw [hp]; exact hf)
  filter_upwards [(tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually hev, Filter.eventually_gt_atTop 0] with M hM hM0
  have h1 : (D + L fun _ => M⁻¹).discr ≠ 0 := fun h => hM (by rw [hp, h, map_zero])
  have h2 := discr_smul_ne_zero (c := (M : ℂ)) (Complex.ofReal_ne_zero.2 hM0.ne') h1
  have e : (Sum.elim (fun x : Fin n => M * 2 ^ ((x : ℕ) + 1)) ξ : Fin n ⊕ Interval n → ℝ) =
      M • (Sum.elim (fun x : Fin n => 1 * 2 ^ ((x : ℕ) + 1)) 0 + M⁻¹ • Sum.elim (0 : Fin n → ℝ) ξ) := by
    funext i
    rcases i with x | I
    · simp
    · simp [hM0.ne']
  rw [e, map_smul, map_add, map_smul, ← hD, ← hL']
  exact h2

/-- Lines 705-706 and 716-717, and `ae_hasSimpleSpectrum_aux` for the integrated statement. For every value
of the amplitudes the spectrum is simple for almost every field. -/
theorem ae_fieldLaw_hasSimpleSpectrum (W : Interaction) (γ : ℝ) (n : ℕ) (ξ : Interval n → unitInterval) :
    ∀ᵐ h ∂fieldLaw n, HasSimpleSpectrum (hamiltonian W γ (Sum.elim h ξ : Disorder n)) := by
  obtain ⟨M, hM⟩ := (eventually_discr_ne_zero W γ n fun I => (ξ I : ℝ)).exists
  set L : (Fin n → ℝ) →ₗ[ℝ] Op n := (hamLin W γ n).comp
    (LinearMap.pi (Sum.elim (fun x => LinearMap.proj x) fun _ => 0)) with hL
  have hL' : ∀ h : Fin n → ℝ, hamLin W γ n (Sum.elim 0 fun I => (ξ I : ℝ)) + L h =
      hamLin W γ n (Sum.elim h fun I => (ξ I : ℝ)) := by
    intro h
    rw [hL, LinearMap.comp_apply, ← map_add]
    congr 1
    funext i
    rcases i with x | I <;> simp
  have h := ae_discr_ne_zero_affine (fun _ : Fin n => (volume : Measure ℝ).restrict (Icc 0 1))
    (hamLin W γ n (Sum.elim 0 fun I => (ξ I : ℝ))) L (by rw [hL']; exact hM)
  have hmp : MeasurePreserving (fun (h : Fin n → unitInterval) i => (h i : ℝ)) (fieldLaw n)
      (Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)) :=
    measurePreserving_pi _ _ fun _ => unitInterval.measurePreserving_subtypeVal
  rw [← hmp.map_eq] at h
  filter_upwards [ae_of_ae_map hmp.aemeasurable h] with h' hω
  rw [hL'] at hω
  refine hasSimpleSpectrum_of_discr_ne_zero ?_
  have e : (fun i => ((Sum.elim h' ξ : Disorder n) i : ℝ)) =
      Sum.elim (fun x => (h' x : ℝ)) fun I => (ξ I : ℝ) := by
    funext i; rcases i with x | I <;> rfl
  rw [hamiltonian_eq_hamLin, e]
  exact hω

end SpinCorrelations

end
