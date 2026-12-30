module

public import SpinCorrelations.Lib.Prob.SmallSpacing
public import SpinCorrelations.Lib.Prob.CentralLaw
public import SpinCorrelations.Lib.Matrix.FormDet
public import SpinCorrelations.Lib.Matrix.Adjugate

/-! # Proposition 2.2, and the central spacing of a word in the chain -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- Lines 849-853, the two inclusions of events. For `‖v‖ ≤ R` and `0 < t ≤ t₁`: `2 s_min(M) < ε` implies
`F(v) < B₁ε`; if also `t ≥ t₀ > 0`, `gap(K) < ε` implies `F(v) < B₂ε`, also when `K` has a multiple eigenvalue. The constants
`B₁`, `B₂` depend on `m`, `R`, `t₁`, `t₀` only. (With the bounded density of `v` the upper bounds follow from the volume estimate:
`two_sided_of_inclusions`.) -/
theorem formProduct_lt_of_spacing (hm : 1 ≤ m) {R t₁ : ℝ} (hR : 0 ≤ R) (ht₁ : 0 ≤ t₁) :
    (∃ B : ℝ, 0 < B ∧ ∀ (v : Fin m → ℝ) (t ε : ℝ), ‖v‖ ≤ R → 0 < t → t ≤ t₁ → 0 < ε →
      2 * sMin (matM v t) < ε → formProduct v < B * ε) ∧
    ∀ t₀ : ℝ, 0 < t₀ → ∃ B : ℝ, 0 < B ∧ ∀ (v : Fin m → ℝ) (t ε : ℝ), ‖v‖ ≤ R → t₀ ≤ t → t ≤ t₁ → 0 < ε →
      gap (opK v t) < ε → formProduct v < B * ε := by
  have hN : 0 ≤ m * R + t₁ := by positivity
  have hd : ∀ (v : Fin m → ℝ) (s : SignVec m), ‖v‖ ≤ R → |signDot s v| ≤ m * R := fun v s hv =>
    (abs_signDot_le_norm s v).trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m))
  refine ⟨⟨(m * R + t₁) ^ (2 ^ (m - 1) - 1) + 1, by positivity, fun v t ε hv ht ht1 hε h => ?_⟩, fun t₀ ht₀ =>
    ⟨(2 * (m * R + t₁)) ^ (2 * 2 ^ (m - 1) - 2) / t₀ ^ (2 ^ (m - 1) - 1) + 1, by positivity, fun v t ε hv ht ht1 hε h => ?_⟩⟩
  · obtain ⟨h1, -, h2, h3⟩ := formProduct_le_sMin v t
    have h4 : ‖matM v t‖ ≤ m * R + t₁ :=
      (h3 (m * R) (by positivity) fun j _ _ => hd v _ hv).trans (by rw [abs_of_pos ht]; linarith)
    have h5 : ‖matM v t‖ ^ (2 ^ (m - 1) - 1) ≤ (m * R + t₁) ^ (2 ^ (m - 1) - 1) := pow_le_pow_left₀ (norm_nonneg _) h4 _
    have h6 := mul_le_mul_of_nonneg_right h5 (sMin_nonneg v t)
    have h7 : 0 ≤ (m * R + t₁) ^ (2 ^ (m - 1) - 1) := by positivity
    rw [h1]; nlinarith [sMin_nonneg v t]
  · have ht' : 0 < t := ht₀.trans_le ht
    have h2 := (formProduct_le_gap hm v ht'.le).2
    have h4 : ‖opK v t‖ ≤ m * R + t₁ := by
      unfold opK
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
        rw [Complex.norm_real]; exact hd v s hv
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
        exact (mul_le_of_le_one_right ht'.le (norm_opV_le hm)).trans ht1
    have hg : 0 ≤ gap (opK v t) := by
      unfold gap; exact Real.sInf_nonneg (by rintro _ ⟨a, b, -, rfl⟩; exact norm_nonneg _)
    have h5 : (2 * ‖opK v t‖) ^ (2 * 2 ^ (m - 1) - 2) ≤ (2 * (m * R + t₁)) ^ (2 * 2 ^ (m - 1) - 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h6 := h2.trans (mul_le_mul_of_nonneg_right h5 hg)
    have hF : 0 ≤ formProduct v := Finset.prod_nonneg fun _ _ => abs_nonneg _
    have h7 : t₀ ^ (2 ^ (m - 1) - 1) * formProduct v ≤ (2 * (m * R + t₁)) ^ (2 * 2 ^ (m - 1) - 2) * gap (opK v t) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀.le ht _) hF).trans h6
    have h8 : formProduct v ≤ (2 * (m * R + t₁)) ^ (2 * 2 ^ (m - 1) - 2) / t₀ ^ (2 ^ (m - 1) - 1) * gap (opK v t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h9 : 0 ≤ (2 * (m * R + t₁)) ^ (2 * 2 ^ (m - 1) - 2) / t₀ ^ (2 ^ (m - 1) - 1) := by positivity
    nlinarith

/-- Proposition 2.2, lines 797-807. -/
theorem smallSpacing_exponent_aux (hm : 3 ≤ m) (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ) (hlaw : IsAdmissibleLaw μv μt) :
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
        P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ∧
          P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) ∧
    ((∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t) →
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
          P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | gap (opK (v ω) (t ω)) < ε} ∧
            P.real {ω | gap (opK (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) := by
  obtain ⟨r, hr⟩ := hlaw.bounded_support
  obtain ⟨t₁, ht₁⟩ := hlaw.bounded_above
  obtain ⟨⟨B, hB, h1⟩, h2⟩ := formProduct_lt_of_spacing (m := m) (R := max r 0) (t₁ := max t₁ 0) (by omega)
    (le_max_right _ _) (le_max_right _ _)
  have hv : ∀ᵐ v ∂μv, ‖v‖ ≤ max r 0 := hr.mono fun v h => h.trans (le_max_left _ _)
  have ht : ∀ᵐ t ∂μt, 0 < t ∧ t ≤ max t₁ 0 := (hlaw.pos.and ht₁).mono fun t h => ⟨h.1, h.2.trans (le_max_left _ _)⟩
  refine ⟨?_, fun ⟨t₀, ht₀, h0⟩ => ?_⟩
  · exact two_sided_of_inclusions hm hlaw (fun v t => 2 * sMin (matM v t))
      (fun t₀ t ε ht₀ ht hε hε1 v hv => by
        have h := spacing_lt_of_ball hm ht₀ ht hε hε1 hv
        exact h.2.1.trans_lt h.2.2) hB hv ht
      fun v t ε hv ht hε h => h1 v t ε hv ht.1 ht.2 hε h
  · obtain ⟨B', hB', h3⟩ := h2 t₀ ht₀
    exact two_sided_of_inclusions hm hlaw (fun v t => gap (opK v t))
      (fun t₀ t ε ht₀ ht hε hε1 v hv => by
        have h := spacing_lt_of_ball hm ht₀ ht hε hε1 hv
        exact (h.1.trans h.2.1).trans_lt h.2.2) hB' hv (ht.and h0)
      fun v t ε hv ht hε h => h3 v t ε hv ht.2 ht.1.2 hε h

/-- Lines 922-925. The laws of `v` and `t` for a word interval are admissible and depend neither on
`n` nor on the position, so the constants of Proposition 2.2 do not either. -/
theorem centralSpacing_exponent_aux {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hm : 3 ≤ m) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (n a : ℕ) (h : a + wordLen m ≤ n) (ε : ℝ), 0 < ε → ε < ε₀ →
        c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤
            (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ∧
          (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ≤
            C * ε ^ ((m : ℝ) / 2 ^ (m - 1)) := by
  obtain ⟨c, C, ε₀, hc, hC, hε₀, H⟩ := (smallSpacing_exponent_aux.{0, 0} hm _ _ (isAdmissibleLaw_word hγ hγ8 m)).1
  refine ⟨c, C, ε₀, hc, hC, hε₀, fun n a h ε hε hlt => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := word_parameters_indep (n := n) hγ m a h
  have hm1 : Measurable fun ω : Disorder n => effField γ ω m a h := Measurable.of_eval fun j => measurable_effField γ m a h j
  have hm2 : Measurable fun ω : Disorder n => γ ^ wordLen m * wordAmplitude ω m a h := by
    unfold wordAmplitude amplitude; fun_prop
  exact H (Disorder n) (disorderMeasure n) _ _ hm1.aemeasurable hm2.aemeasurable (map_effField_eq γ m a h) h2 h1 ε hε hlt

end SpinCorrelations

end
