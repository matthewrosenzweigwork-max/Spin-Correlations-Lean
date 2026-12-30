module

public import SpinCorrelations.Lib.Prob.PrintedSteps
public import SpinCorrelations.Lib.Prob.SmallSpacing
public import SpinCorrelations.Lib.Prob.SublevelVolume

/-! # Printed middle members of three displays: lines 818-823, 881-890 and 902-913

Each display is stated with its whole chain. No other file needs these theorems. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-! ### Lines 818-823 -/

/-- Lines 818-823, the display with its middle member. The laws of `v` and `t` are as in Proposition 2.2, `m ≥ 3`, `D = 2^{m-1}`,
`ℙ(t ≥ t₀) > 0`, and `c` is small as in lines 809-823 (`spacing_chain`). There is `c_m > 0` such that for all sufficiently small `ε`, and all independent `v`, `t` with these laws,
`ℙ(2 s_min(M) < ε) ≥ ℙ(t ≥ t₀) ℙ(‖v‖_∞ < c ε^{1/D}) ≥ c_m ε^{m/D}`. -/
theorem prob_small_spacing_chain {m : ℕ} (hm : 3 ≤ m) {μv : Measure (Fin m → ℝ)} {μt : Measure ℝ} [IsProbabilityMeasure μt]
    (hlaw : IsAdmissibleLaw μv μt) {t₀ c : ℝ} (ht₀ : 0 < t₀) (hpos : 0 < μt (Set.Ici t₀)) (hc : 0 < c) (hc' : c ≤ min 1 t₀ / (2 * m)) :
    ∃ cm ε₀ : ℝ, 0 < cm ∧ 0 < ε₀ ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (v : Ω → Fin m → ℝ) (t : Ω → ℝ),
      AEMeasurable v P → AEMeasurable t P → P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P → ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        P.real {ω | t₀ ≤ t ω} * P.real {ω | ‖v ω‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} ≤ P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ∧
          cm * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | t₀ ≤ t ω} * P.real {ω | ‖v ω‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} := by
  obtain ⟨f, -, hf, -, δ, κ, hδ, hκ, hfκ⟩ := hlaw.density
  have hD : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  have hpos' : 0 < μt.real (Set.Ici t₀) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  refine ⟨μt.real (Set.Ici t₀) * (κ * (2 * c) ^ m), min ((1 / 2) ^ 2 ^ (m - 1)) ((δ / c) ^ ((2 : ℝ) ^ (m - 1))), by positivity,
    lt_min (by positivity) (by positivity), fun Ω _ P _ v t hvm htm hv ht hi ε hε hεlt => ?_⟩
  have h1 := hεlt.trans_le (min_le_left _ _)
  have h2 := hεlt.trans_le (min_le_right _ _)
  have hcδ : c * ε ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ δ := by
    have h3 := Real.rpow_le_rpow hε.le h2.le (show (0 : ℝ) ≤ 1 / 2 ^ (m - 1) by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hD.ne', Real.rpow_one, le_div_iff₀ hc] at h3
    linarith
  have hb : MeasurableSet {v : Fin m → ℝ | ‖v‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} := measurableSet_lt measurable_norm measurable_const
  -- independence
  have hprod : P.real {ω | t₀ ≤ t ω ∧ ‖v ω‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} =
      P.real {ω | t₀ ≤ t ω} * P.real {ω | ‖v ω‖ < c * ε ^ ((1 : ℝ) / 2 ^ (m - 1))} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (hi.symm.measure_inter_preimage_eq_mul _ _ measurableSet_Ici hb)
  rw [← hprod]
  refine ⟨measureReal_mono fun ω hω => ?_, prob_ball_ge hf hκ.le hfκ P hvm htm hv ht hi hc hε hcδ⟩
  obtain ⟨-, -, h4, h5, h6⟩ := spacing_chain hm ht₀ hω.1 hε h1 hc hc' hω.2
  exact (h4.trans h5).trans_lt h6

/-! ### Lines 866-890 -/

/-- `b_0 = 0` and `b_i = 2^{i-1}` for `i ≥ 1` (line 869). -/
def breakPos (i : ℕ) : ℕ := if i = 0 then 0 else 2 ^ (i - 1)

theorem breakPos_succ (i : ℕ) : breakPos (i + 1) = 2 ^ i := by simp [breakPos]

theorem breakPos_mono (i : ℕ) : breakPos i ≤ breakPos (i + 1) := by
  rcases i with _ | i
  · simp [breakPos]
  · rw [breakPos_succ, breakPos_succ]; exact Nat.pow_le_pow_right two_pos (Nat.le_succ i)

/-- The sum of the exponents telescopes. -/
theorem sum_breakPos (j : ℕ) : ∑ i ∈ Finset.Icc 1 j, (breakPos i - breakPos (i - 1)) = breakPos j := by
  induction j with
  | zero => simp [breakPos]
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    have := breakPos_mono j
    omega

/-- Substitution of `y = x_m`, `r_i = x_i/x_{i+1}` in a product of powers. -/
theorem prod_pow_ratio {x : ℕ → ℝ} (e : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (hx : ∀ i ∈ Finset.Icc 1 m, x i ≠ 0) :
    ∏ i ∈ Finset.Icc 1 m, x i ^ e i = x m ^ (∑ i ∈ Finset.Icc 1 m, e i) * ∏ j ∈ Finset.Ico 1 m, (x j / x (j + 1)) ^ (∑ i ∈ Finset.Icc 1 j, e i) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : x (m + 1) ≠ 0 := hx _ (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [Finset.prod_Icc_succ_top (by omega), ih fun i hi => hx i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1, (Finset.mem_Icc.1 hi).2.trans (Nat.le_succ m)⟩),
      Finset.prod_Ico_succ_top hm, Finset.sum_Icc_succ_top (by omega), pow_add, div_pow]
    field_simp

/-- The product over the positions `p = 0, …, 2^M - 1` in groups: `x_i` occurs `b_i - b_{i-1}` times. -/
theorem prod_size_eq_prod_breakPos (x : ℕ → ℝ) (M : ℕ) :
    ∏ p ∈ Finset.range (2 ^ M), x (Nat.size p + 1) = ∏ i ∈ Finset.Icc 1 (M + 1), x i ^ (breakPos i - breakPos (i - 1)) := by
  induction M with
  | zero => simp [breakPos]
  | succ M ih =>
    have h1 : ∀ p ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)), x (Nat.size p + 1) = x (M + 1 + 1) := fun p hp => by
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hp
      rw [le_antisymm (Nat.size_le.2 h3) (Nat.lt_size.2 h2)]
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    simp only [Finset.range_eq_Ico]
    rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le (2 ^ M)) (Nat.pow_le_pow_right two_pos (Nat.le_succ M)), Finset.prod_congr rfl h1, Finset.prod_const,
      Nat.card_Ico, Nat.add_sub_cancel, breakPos_succ, breakPos_succ]

/-- Lines 881-890, the display with its middle member. Let `t_0, t_1, …` be the retained sign vectors of `v` (lines 859-863), counted from zero, and
`x_i = |t_{i-1}·v|`, `1 ≤ i ≤ m`, all different from zero; `y = x_m`, `r_j = x_j/x_{j+1}`. Then
`F(v) ≥ ∏_{i=1}^m x_i^{b_i-b_{i-1}} = y^{b_m} ∏_{j=1}^{m-1} r_j^{∑_{i=1}^j (b_i-b_{i-1})} = y^D ∏_{j=1}^{m-1} r_j^{b_j}`. (`b` is nondecreasing, `breakPos_mono`, so the
differences are those of integers.) -/
theorem formProduct_ge_chain {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t : ℕ → SignVec m} (ht : ∀ i < m,
    sgn (t i) ∉ Submodule.span ℝ ((fun j => sgn (t j)) '' Set.Iio i) ∧
      ∀ s : SignVec m, sgn s ∉ Submodule.span ℝ ((fun j => sgn (t j)) '' Set.Iio i) → |signDot (t i) v| ≤ |signDot s v|)
    {x : ℕ → ℝ} (hx : ∀ i, x i = |signDot (t (i - 1)) v|) (hx0 : ∀ i ∈ Finset.Icc 1 m, x i ≠ 0) :
    ∏ i ∈ Finset.Icc 1 m, x i ^ (breakPos i - breakPos (i - 1)) ≤ formProduct v ∧
      ∏ i ∈ Finset.Icc 1 m, x i ^ (breakPos i - breakPos (i - 1)) =
        x m ^ breakPos m * ∏ j ∈ Finset.Ico 1 m, (x j / x (j + 1)) ^ (∑ i ∈ Finset.Icc 1 j, (breakPos i - breakPos (i - 1))) ∧
      x m ^ breakPos m * ∏ j ∈ Finset.Ico 1 m, (x j / x (j + 1)) ^ (∑ i ∈ Finset.Icc 1 j, (breakPos i - breakPos (i - 1))) =
        x m ^ 2 ^ (m - 1) * ∏ j ∈ Finset.Ico 1 m, (x j / x (j + 1)) ^ breakPos j := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := formProduct_ge hm ht
    have h2 := prod_size_eq_prod_breakPos x (m - 1)
    rw [Nat.sub_add_cancel hm] at h2
    rw [← h2]
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun p _ => ?_)) h1
    rw [hx, Nat.add_sub_cancel]
  · rw [prod_pow_ratio _ hm hx0, sum_breakPos]
  · simp only [sum_breakPos]
    rw [show breakPos m = 2 ^ (m - 1) by rw [← breakPos_succ, Nat.sub_add_cancel hm]]

/-! ### Lines 902-913 -/

/-- Lines 902-913, the display with its first member, as an iterated integral, and its use. `m = M + 1`, `D = 2^M`, `b = β > 0`, and
`r = (r_1, …, r_{m-1})` is indexed by `l = i - 1`, so `b_i = 2^l`. For a choice `τ` of basis and signs, the part of `{F < β}` where `(τ_i·v)_i` lies in the piece has volume at most
`∫_{(0,1)^{m-1}} (∫_0^{β^{1/D} ∏ r_i^{-b_i/D}} y^{m-1} dy) ∏ r_i^{i-1} dr = (β^{m/D}/m) ∏_{i=1}^{m-1} ∫_0^1 r^{i-1-m b_i/D} dr = (β^{m/D}/m) ∏_{i=1}^{m-1} ∫_0^1 r^{i-1-m 2^{i-m}} dr`,
as identities in `[0,∞]`. -/
theorem piece_volume_chain (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∀ τ : Fin (M + 1) → SignVec (M + 1), (LinearIndependent ℝ fun i => sgn (τ i)) →
      volume ({v : Fin (M + 1) → ℝ | formProduct v < β} ∩ signMap τ ⁻¹' pieceX M β) ≤
        ∫⁻ r in Set.univ.pi fun _ : Fin M => Set.Ioo (0 : ℝ) 1,
          (∫⁻ y in Set.Ioo 0 (β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M))), ENNReal.ofReal (y ^ M)) *
            ENNReal.ofReal (∏ l, r l ^ (l : ℕ))) ∧
      ∫⁻ r in Set.univ.pi fun _ : Fin M => Set.Ioo (0 : ℝ) 1,
          (∫⁻ y in Set.Ioo 0 (β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M))), ENNReal.ofReal (y ^ M)) *
            ENNReal.ofReal (∏ l, r l ^ (l : ℕ)) =
        ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) *
          ∏ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) ∧
      ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) *
          ∏ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) =
        ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) *
          ∏ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * (2 : ℝ) ^ (((l : ℕ) + 1 : ℤ) - (M + 1 : ℤ)))) := by
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin M => Set.Ioo (0 : ℝ) 1) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  -- the iterated integral
  have hmid : ∫⁻ r in Set.univ.pi fun _ : Fin M => Set.Ioo (0 : ℝ) 1,
          (∫⁻ y in Set.Ioo 0 (β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M))), ENNReal.ofReal (y ^ M)) *
            ENNReal.ofReal (∏ l, r l ^ (l : ℕ)) =
        ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) *
          ∏ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) := by
    have hpt : ∀ r ∈ Set.univ.pi fun _ : Fin M => Set.Ioo (0 : ℝ) 1,
        (∫⁻ y in Set.Ioo 0 (β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M))), ENNReal.ofReal (y ^ M)) *
            ENNReal.ofReal (∏ l, r l ^ (l : ℕ)) =
          ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) * ∏ l, ENNReal.ofReal (r l ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) := by
      intro r hr
      have hr0 : ∀ l, 0 < r l := fun l => (hr l (Set.mem_univ l)).1
      set Y := β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M)) with hY
      have hY0 : 0 < Y := mul_pos (Real.rpow_pos_of_pos hβ _) (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hr0 l) _)
      have h1 := lintegral_rpow_Ioo (s := (M : ℝ)) (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
                                                       linarith) hY0.le
      simp only [Real.rpow_natCast] at h1
      rw [h1, ← ENNReal.ofReal_prod_of_nonneg fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e3 : Y ^ ((M : ℝ) + 1) = β ^ ((M + 1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((M + 1) * 2 ^ (l : ℕ) / 2 ^ M : ℝ)) := by
        rw [hY, Real.mul_rpow (Real.rpow_pos_of_pos hβ _).le (Finset.prod_nonneg fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le), ← Real.rpow_mul hβ.le,
          ← Real.finsetProd_rpow _ _ fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le]
        congr 1
        · congr 1; ring
        · refine Finset.prod_congr rfl fun l _ => ?_
          rw [← Real.rpow_mul (hr0 l).le]; congr 1; ring
      have e4 : ∏ l, r l ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M) =
          (∏ l, r l ^ (l : ℕ)) * ∏ l, r l ^ (-((M + 1) * 2 ^ (l : ℕ) / 2 ^ M : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [sub_eq_add_neg, Real.rpow_add (hr0 l), Real.rpow_natCast]
      rw [e3, e4]; ring
    have hfm : ∀ l : Fin M, Measurable fun r : ℝ => ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) := fun l =>
      Measurable.ennreal_ofReal (by fun_prop)
    rw [setLIntegral_congr_fun hbox hpt, lintegral_const_mul _ (by fun_prop)]
    congr 1
    rw [volume_pi, Measure.restrict_pi_pi]
    exact lintegral_pi_prod (fun _ : Fin M => volume.restrict (Set.Ioo (0 : ℝ) 1)) hfm
  refine ⟨fun τ hτ => ?_, hmid, ?_⟩
  · -- the volume of the piece in the variables `x` is the integral of the Jacobian over the set of the `(r, y)`
    have h1 := lintegral_abs_det_fderiv_eq_addHaar_image volume (measurableSet_sublevelZ M β)
      (fun z _ => (hasFDerivAt_coneMap M z).hasFDerivWithinAt) ((injOn_coneMap M).mono Set.inter_subset_left)
    have h2 : ∫⁻ z in sublevelZ M β, ENNReal.ofReal |(coneDeriv M z).det| = ∫⁻ z in sublevelZ M β, ENNReal.ofReal (∏ l, z l ^ (l : ℕ)) :=
      setLIntegral_congr_fun (measurableSet_sublevelZ M β) fun z hz => by
        rw [det_coneDeriv, abs_of_nonneg (Finset.prod_nonneg fun l _ => pow_nonneg (hz.1 l).1.le _)]
    rw [h2, lintegral_sublevelZ M hβ, ← hmid] at h1
    rw [h1]
    refine (measure_mono Set.inter_subset_right).trans ?_
    have h3 := one_le_abs_det_signMap hτ
    have h0 : LinearMap.det (signMap τ) ≠ 0 := fun h => by rw [h, abs_zero] at h3; linarith
    rw [Measure.addHaar_preimage_linearMap volume h0]
    refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.ofReal_one, abs_inv]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ h3)
  · have h : ∀ l : Fin M, (M + 1 : ℝ) * 2 ^ (l : ℕ) / 2 ^ M = (M + 1) * (2 : ℝ) ^ (((l : ℕ) + 1 : ℤ) - (M + 1 : ℤ)) := fun l => by
      rw [add_sub_add_right_eq_sub, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
    simp only [h]

end SpinCorrelations

end
