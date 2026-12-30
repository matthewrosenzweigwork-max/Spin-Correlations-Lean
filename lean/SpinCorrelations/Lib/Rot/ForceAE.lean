module

public import SpinCorrelations.Lib.Rot.Force
public import SpinCorrelations.Lib.Rot.Conditional
public import SpinCorrelations.Lib.Prob.SimpleSpectrum
public import SpinCorrelations.Definitions

/-! (4.28) almost surely, and `C_n ≥ 1`, for every interaction. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {n : ℕ} {γ c : ℝ} {W : Interaction} {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n}
  {A : ℕ → Interval n → Disorder n → Op n} {Cn : Disorder n → ℝ≥0∞}

theorem rpow_neg_eq_exp (hγ : 0 < γ) (hγ1 : γ < 1) (c x : ℝ) :
    γ ^ (-(c * x)) = Real.exp (c * |Real.log γ| / 2 * x) ^ 2 := by
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hγ, abs_of_neg (Real.log_neg hγ hγ1)]
  congr 1
  push_cast
  ring

/-- Lines 1539-1562, (4.28), lines 1558-1562: almost surely, wherever some unit eigenvector has `|Cov(J_x, J_{x'})| ≥ 1/2`, one has
`1/2 ≤ 2 C_n² γ^{c ℓ_n(D)}`, for `D` strictly between the two pairs of sites; equivalently `C_n ≥ (1/2) e^{(c|log γ|/2) ℓ_n(D)}`.
The eigenvector on `E_n` is the premise lines 1508-1519, inside the statement. Simplicity of the spectrum is `ae_hasSimpleSpectrum_aux`. -/
theorem ae_force (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hU : IsMeasurableDiagonalization W γ U)
    (hL : TranslateLocality γ c B U A Cn) {x x' : ℕ} (hx : x + 2 ≤ n) (hx' : x' + 2 ≤ n) {D : Finset (Fin n)}
    (hD : ∀ y ∈ D, x + 1 < (y : ℕ) ∧ (y : ℕ) < x') :
    ∀ᵐ ω ∂disorderMeasure n, (∃ v : Config n → ℂ, braket v v = 1 ∧ (∃ E : ℝ, hamiltonian W γ ω *ᵥ v = (E : ℂ) • v) ∧
      1 / 2 ≤ ‖cov v (opJAt n x hx) (opJAt n x' hx')‖) →
        ENNReal.ofReal (1 / 2) ≤ 2 * Cn ω ^ 2 * ENNReal.ofReal (γ ^ (c * (uncovered (coveredSites B ω) D : ℝ))) ∧
          ENNReal.ofReal (1 / 2 * Real.exp (c * |Real.log γ| / 2 * uncovered (coveredSites B ω) D)) ≤ Cn ω := by
  filter_upwards [hL, hU.ae_eigenvector (ae_hasSimpleSpectrum_aux W γ n)] with ω h1 h2
  rintro ⟨v, hv, hE, hcov⟩
  obtain ⟨σ, z, hz, rfl⟩ := h2 v hv hE
  rw [cov_smul hz] at hcov
  obtain ⟨h3, h4, h5⟩ := h1 x hx
  obtain ⟨h3', h4', h5'⟩ := h1 x' hx'
  set 𝓡 := coveredSites B ω
  set S := Interval.ofStartLen x 2 two_pos hx
  set S' := Interval.ofStartLen x' 2 two_pos hx'
  set w := localWeight γ c 𝓡 S fun I => A x I ω
  set w' := localWeight γ c 𝓡 S' fun I => A x' I ω
  have hw : 0 ≤ w := localWeight_nonneg hγ _ _ _
  have hw' : 0 ≤ w' := localWeight_nonneg hγ _ _ _
  have h6 := weight_mul_norm_cov_le hγ hγ1.le hc (hU.unitary ω) (S := S) (S' := S') (D := D) (fun y hy => by
    have := hD y hy
    simp only [Fin.lt_def, S, S', Interval.ofStartLen]
    omega) 𝓡 h3 h3' h4 h4' σ
  set ℓ : ℝ := (uncovered 𝓡 D : ℝ)
  set e := Real.exp (c * |Real.log γ| / 2 * ℓ)
  have he : 0 < e := Real.exp_pos _
  have h7 : e ^ 2 * (1 / 2) ≤ 2 * w * w' := by
    rw [rpow_neg_eq_exp hγ hγ1 c ℓ] at h6
    exact (mul_le_mul_of_nonneg_left hcov (by positivity)).trans h6
  have hM : 1 / 2 * e ≤ max w w' := by
    refine le_of_sq_le_sq ?_ (hw.trans (le_max_left _ _))
    have h8 : w * w' ≤ max w w' ^ 2 := by
      rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hw' (hw.trans (le_max_left _ _))
    nlinarith
  have h9 : ENNReal.ofReal (max w w') ≤ Cn ω := by
    rcases max_cases w w' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact h5
    · exact h5'
  refine ⟨?_, (ENNReal.ofReal_le_ofReal hM).trans h9⟩
  have h10 : γ ^ (c * ℓ) * e ^ 2 = 1 := by
    rw [← rpow_neg_eq_exp hγ hγ1 c ℓ, ← Real.rpow_add hγ]; simp
  have h11 : (1 / 2 : ℝ) ≤ 2 * max w w' ^ 2 * γ ^ (c * ℓ) := by
    have h12 : 0 < γ ^ (c * ℓ) := Real.rpow_pos_of_pos hγ _
    have h13 : (1 / 2 * e) ^ 2 ≤ max w w' ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
    nlinarith [mul_le_mul_of_nonneg_right h13 h12.le]
  calc _ ≤ ENNReal.ofReal (2 * max w w' ^ 2 * γ ^ (c * ℓ)) := ENNReal.ofReal_le_ofReal h11
    _ = 2 * ENNReal.ofReal (max w w') ^ 2 * ENNReal.ofReal (γ ^ (c * ℓ)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow (hw.trans (le_max_left _ _))]
    _ ≤ _ := by gcongr

/-- Lines 1634-1636: `C_n ≥ ‖J_x‖ = 1` almost surely, since the weights in (1.9) are at least `1`. The premise
`‖J_x‖ = 1` comes from `opJ_properties`. -/
theorem ae_one_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hU : ∀ ω, U ω ∈ unitaryGroup (Config n) ℂ)
    (hL : TranslateLocality γ c B U A Cn) {x : ℕ} (hx : x + 2 ≤ n) (hJ : ‖opJAt n x hx‖ = 1) :
    ∀ᵐ ω ∂disorderMeasure n, 1 ≤ Cn ω := by
  filter_upwards [hL] with ω h1
  obtain ⟨_, h4, h5⟩ := h1 x hx
  refine le_trans ?_ h5
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : ‖(U ω)ᴴ * opJAt n x hx * U ω‖ = 1 := by
    rw [CStarRing.norm_mul_mem_unitary (E := Op n) _ (hU ω), ← hJ]
    exact CStarRing.norm_mem_unitary_mul (E := Op n) _ (Unitary.star_mem (hU ω))
  rw [← h6, h4]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (neg_nonpos.2 (by positivity))

end SpinCorrelations
