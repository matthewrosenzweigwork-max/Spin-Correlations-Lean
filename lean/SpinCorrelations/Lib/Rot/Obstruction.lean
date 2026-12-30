module

public import SpinCorrelations.Lib.Rot.ForceAE

/-! The lower bound for `‖C_n‖_{L^p}` (lines 1564-1636) for an interaction and events `E_n` with the properties used in the proof, so that
the main family and the fast family are two instances. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

/-- Helper: what the proof uses of `E_n`, for `n ≥ n₀`. The words occupy the sites before `p n` and from `q n` on,
`D = [p n, q n)`, and the observables are `J` at the sites `9, 10` and `q n + 9, q n + 10`. The fields are lines 1494-1506 (positions), lines 1508-1519 (no
coordinate inside `D`; `P(E_n) ≥ e^{-f n}`; a large covariance almost surely on `E_n`). -/
structure ObstructionInput (W : Interaction) (γ : ℝ) (f : ℕ → ℝ) (p q : ℕ → ℕ) (E : ∀ n, Set (Disorder n)) (n₀ : ℕ) :
    Prop where
  left : ∀ n, n₀ ≤ n → 11 ≤ p n
  right : ∀ n, n₀ ≤ n → q n + 11 ≤ n
  measurable : ∀ n, n₀ ≤ n → MeasurableSet[coordSigma (insideCoords (midSites n (p n) (q n) 0))ᶜ] (E n)
  prob : ∀ n, n₀ ≤ n → Real.exp (-f n) ≤ (disorderMeasure n).real (E n)
  covariance : ∀ n, n₀ ≤ n → ∀ (hx : 9 + 2 ≤ n) (hx' : q n + 9 + 2 ≤ n), ∀ᵐ ω ∂disorderMeasure n, ω ∈ E n →
    ∃ v : Config n → ℂ, braket v v = 1 ∧ (∃ E : ℝ, hamiltonian W γ ω *ᵥ v = (E : ℂ) • v) ∧
      1 / 2 ≤ ‖cov v (opJAt n 9 hx) (opJAt n (q n + 9) hx')‖

variable {W : Interaction} {γ c α : ℝ} {f : ℕ → ℝ} {p q : ℕ → ℕ} {E : ∀ n, Set (Disorder n)} {n₀ : ℕ}

/-- (4.31), lines 1587-1594: `P(X_n | E_n) ≤ n² γ^{c h^α} / P(E_n) ≤ exp(2 log n + f - c |log γ| h^α)` if `P(E_n) ≥ e^{-f}`. -/
theorem cond_intrusion_le {n : ℕ} (hn : 1 ≤ n) (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (hα : 0 ≤ α)
    {B : Interval n → Set (Disorder n)} (hB : CoverCondition γ α c B) {E : Set (Disorder n)} (hE : MeasurableSet E)
    {f : ℝ} (hP : Real.exp (-f) ≤ (disorderMeasure n).real E) (p q h : ℕ) :
    ((disorderMeasure n)[|E]).real (intrusion B (midSites n p q 0) (midSites n p q h)) ≤
        (n : ℝ) ^ 2 * γ ^ (c * (h : ℝ) ^ α) / (disorderMeasure n).real E ∧
      (n : ℝ) ^ 2 * γ ^ (c * (h : ℝ) ^ α) / (disorderMeasure n).real E ≤
        Real.exp (2 * Real.log n + f - c * |Real.log γ| * (h : ℝ) ^ α) := by
  have h0 : 0 < (disorderMeasure n).real E := (Real.exp_pos _).trans_le hP
  constructor
  · exact (cond_real_le hE _).trans (div_le_div_of_nonneg_right (prob_intrusion_le hγ hγ1.le hc hα hB p q h) h0.le)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : Real.exp (2 * Real.log n + f - c * |Real.log γ| * (h : ℝ) ^ α) =
        (n : ℝ) ^ 2 * γ ^ (c * (h : ℝ) ^ α) / Real.exp (-f) := by
      rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add, Real.rpow_def_of_pos hγ, abs_of_neg (Real.log_neg hγ hγ1)]
      nth_rewrite 2 [← Real.exp_log hn']
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hP

/-- The lower bound for `E C_n^s` at one `n`, lines 1599-1627: with `h` such that `P(X_n | E_n) ≤ 1/n`,
`E C_n^s ≥ exp(s (g (E ℓ_n([1,n]) - p - (n - q) - 2h - 1) - log 2) - f)`, `g = c|log γ|/2`. -/
theorem ObstructionInput.le_lintegral (hI : ObstructionInput W γ f p q E n₀) (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c)
    {n : ℕ} (hn : n₀ ≤ n) {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n}
    {A : ℕ → Interval n → Disorder n → Op n} {Cn : Disorder n → ℝ≥0∞} (hB : CoverCondition γ α c B)
    (hU : IsMeasurableDiagonalization W γ U) (hL : TranslateLocality γ c B U A Cn) {h : ℕ}
    (hX : n * ((disorderMeasure n)[|E n]).real (intrusion B (midSites n (p n) (q n) 0) (midSites n (p n) (q n) h)) ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.exp (s * (c * |Real.log γ| / 2 *
        (∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
          ((p n + (n - q n) + 2 * h : ℕ) : ℝ) - 1) - Real.log 2) - f n)) ≤ ∫⁻ ω, Cn ω ^ s ∂disorderMeasure n := by
  have h1 := hI.left n hn
  have h2 := hI.right n hn
  have hE := hI.measurable n hn
  have hP := hI.prob n hn
  have h0' : 0 < (disorderMeasure n).real (E n) := (Real.exp_pos _).trans_le hP
  have h0 : disorderMeasure n (E n) ≠ 0 := fun h => by simp [measureReal_def, h] at h0'
  have hg : 0 ≤ c * |Real.log γ| / 2 := by positivity
  have hforce : ∀ᵐ ω ∂disorderMeasure n, ω ∈ E n → ENNReal.ofReal (1 / 2 * Real.exp (c * |Real.log γ| / 2 *
      uncovered (coveredSites B ω) (midSites n (p n) (q n) 0))) ≤ Cn ω := by
    filter_upwards [hI.covariance n hn (by omega) (by omega), ae_force hγ hγ1 hc hU hL (x := 9) (x' := q n + 9)
      (D := midSites n (p n) (q n) 0) (by omega) (by omega) fun y hy => by rw [mem_midSites] at hy; omega] with ω h3 h4 h5
    exact (h4 (h3 h5)).2
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (jensen_lintegral_rpow hB.measurableSet_event (measurableSet_of_coordSigma hE) h0 hs hforce)
  have h3 := le_cond_integral_uncovered hB (midSites_subset (n := n) (p := p n) (q := q n) (Nat.zero_le h)) hE h0
  have h4 : ((midSites n (p n) (q n) h)ᶜ.card : ℝ) ≤ ((p n + (n - q n) + 2 * h : ℕ) : ℝ) := by
    exact_mod_cast card_compl_midSites_le (by omega)
  set M := ∫ ω, (uncovered (coveredSites B ω) (midSites n (p n) (q n) 0) : ℝ) ∂(disorderMeasure n)[|E n]
  set L := ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n
  have h5 : L - ((p n + (n - q n) + 2 * h : ℕ) : ℝ) - 1 ≤ M := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hg
  have e : (1 / 2 : ℝ) ^ s = Real.exp (-(s * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; congr 1; ring
  calc _ ≤ Real.exp (-(s * Real.log 2)) * Real.exp (-f n) * Real.exp (s * (c * |Real.log γ| / 2) * M) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h6 hs.le]
    _ ≤ _ := by
        rw [e]
        gcongr

/-- Lines 1610-1636 in the form needed for the proposition, lines 1621-1636. If the error terms are `O(G n)` and `G` is bounded below
for `n ≥ 2`, then one `K` serves all `n ≥ 2` and all data: for `n ≥ n₀` by the lower bound above, for the finitely many smaller `n` by
`C_n ≥ 1`. The premise `‖J_x‖ = 1` comes from `opJ_properties`. -/
theorem ObstructionInput.exists_constant (hI : ObstructionInput W γ f p q E n₀) (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c)
    (hα : 0 ≤ α) (hJ : ∀ n x h, ‖opJAt n x h‖ = 1) (h : ℕ → ℕ) (hn₀ : 1 ≤ n₀)
    (hh : ∀ n, n₀ ≤ n → 3 * Real.log n + f n ≤ c * |Real.log γ| * (h n : ℝ) ^ α)
    {G : ℕ → ℝ} {δ K₀ : ℝ} (hδ : 0 < δ) (hG : ∀ n, 2 ≤ n → δ ≤ G n)
    (hK₀ : ∀ n, n₀ ≤ n → ((p n + (n - q n) + 2 * h n : ℕ) : ℝ) + 1 ≤ K₀ * G n ∧ f n ≤ K₀ * G n)
    {P : ℝ≥0∞} (hP : 0 < P) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
      CoverCondition γ α c B → IsMeasurableDiagonalization W γ U → TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
          ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n - K * G n)) ≤
            eLpNorm Cn P (disorderMeasure n) := by
  set g := c * |Real.log γ| / 2 with hg'
  have hg : 0 ≤ g := by positivity
  set s : ℝ := if P = ∞ then 1 else P.toReal with hs'
  have hs : 0 < s := by
    rw [hs']; split_ifs with h1
    · exact one_pos
    · exact ENNReal.toReal_pos hP.ne' h1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ), fun n hn B U A Cn hB hU hL => ?_⟩
  set L := ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n
  have hGn := hG n hn
  have hG0 : 0 < G n := hδ.trans_le hGn
  by_cases hn' : n₀ ≤ n
  · have hlow (t : ℝ) (ht : 0 < t) (hts : t = s) :
        ENNReal.ofReal (Real.exp (t * (g * L - max (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ) * G n))) ≤
          ∫⁻ ω, Cn ω ^ t ∂disorderMeasure n := by
      have hX := cond_intrusion_le (hn₀.trans hn') hγ hγ1 hc.le hα hB (measurableSet_of_coordSigma (hI.measurable n hn'))
        (hI.prob n hn') (p n) (q n) (h n)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h1 : n * ((disorderMeasure n)[|E n]).real
          (intrusion B (midSites n (p n) (q n) 0) (midSites n (p n) (q n) (h n))) ≤ 1 := by
        calc _ ≤ (n : ℝ) * Real.exp (-Real.log n) := by
              refine mul_le_mul_of_nonneg_left ((hX.1.trans hX.2).trans (Real.exp_le_exp.2 ?_)) hn0.le
              linarith [hh n hn']
          _ = 1 := by rw [Real.exp_neg, Real.exp_log hn0, mul_inv_cancel₀ hn0.ne']
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hI.le_lintegral hγ hγ1 hc.le hn' hB hU hL h1 ht)
      obtain ⟨h2, h3⟩ := hK₀ n hn'
      have h4 := mul_le_mul_of_nonneg_left h2 hg
      have h5 : Real.log 2 ≤ Real.log 2 / δ * G n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; exact mul_le_mul_of_nonneg_left hGn hl2.le
      have h6 : f n ≤ t * (K₀ / s * G n) := by
        rw [hts]; calc f n ≤ K₀ * G n := h3
          _ = _ := by field_simp
      have h7 := mul_le_mul_of_nonneg_right (le_max_left (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ)) hG0.le
      have h8 : g * L - max (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ) * G n + K₀ / s * G n ≤
          g * (L - ((p n + (n - q n) + 2 * h n : ℕ) : ℝ) - 1) - Real.log 2 := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 ht.le
      rw [← hg']
      linarith
    refine le_eLpNorm_of_le_lintegral hP (fun hP' => ?_) fun hP' => ?_
    · simpa using hlow 1 one_pos (by simp [hs', hP'])
    · exact hlow P.toReal (ENNReal.toReal_pos hP.ne' hP') (by simp [hs', hP'])
  · have h1 : (n : ℝ) ≤ n₀ := by exact_mod_cast (not_le.1 hn').le
    have h2 : L ≤ n := by
      have := integral_mono (integral_uncovered (measurableSet_mem_coveredSites hB.measurableSet_event) Finset.univ).1
        (integrable_const (n : ℝ)) (μ := disorderMeasure n) fun ω => by
          show (uncovered (coveredSites B ω) Finset.univ : ℝ) ≤ n
          exact_mod_cast (uncovered_le_card _ _).trans_eq (Finset.card_fin n)
      simpa using this
    have h3 : g * L - max (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ) * G n ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_right (le_max_right (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ)) hG0.le
      have h5 : g * n₀ ≤ g * n₀ / δ * G n := by
        have h6 : g * n₀ * 1 ≤ g * n₀ * (G n / δ) :=
          mul_le_mul_of_nonneg_left ((one_le_div hδ).2 hGn) (mul_nonneg hg (Nat.cast_nonneg _))
        calc g * n₀ = g * n₀ * 1 := (mul_one _).symm
          _ ≤ g * n₀ * (G n / δ) := h6
          _ = g * n₀ / δ * G n := by ring
      have h6 := mul_le_mul_of_nonneg_left (h2.trans h1) hg
      linarith
    have h4 := ae_one_le hγ hγ1.le hc.le hU.unitary hL (x := 0) (by omega) (hJ _ _ _)
    have h5 (t : ℝ) (ht : 0 < t) : ENNReal.ofReal (Real.exp (t * (g * L -
        max (g * K₀ + Real.log 2 / δ + K₀ / s) (g * n₀ / δ) * G n))) ≤ ∫⁻ ω, Cn ω ^ t ∂disorderMeasure n := by
      calc _ ≤ (1 : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.le h3))
        _ = ∫⁻ _ω, 1 ∂disorderMeasure n := by simp
        _ ≤ _ := lintegral_mono_ae (by filter_upwards [h4] with ω hω using ENNReal.one_le_rpow hω ht)
    refine le_eLpNorm_of_le_lintegral hP (fun _ => by simpa using h5 1 one_pos) fun hP' =>
      h5 P.toReal (ENNReal.toReal_pos hP.ne' hP')

end SpinCorrelations
