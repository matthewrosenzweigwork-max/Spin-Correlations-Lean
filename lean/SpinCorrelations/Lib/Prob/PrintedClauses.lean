module

public import SpinCorrelations.Lib.Prob.MainSpacing
public import SpinCorrelations.Lib.Prob.Numerics27
public import SpinCorrelations.Lib.Prob.SignSpan
public import SpinCorrelations.Lib.Prob.ConeMap
public import SpinCorrelations.Lib.Prob.BadEvent
public import SpinCorrelations.Lib.Matrix.WordRotation
public import Mathlib.Probability.Independence.Integration

/-! # Printed clauses of steps whose conclusion is proved elsewhere

Each theorem states one clause or one member of a printed display that no other statement contains. No other file needs them. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory Set

/-! ### Sections 2.3 and 2.4: one word -/

/-- `n ≤ 2^m` and `s/2 ≤ D = 2^{m-1}` for `m = ⌈log₂ s⌉`, `n ≤ s` (lines 721, 760). -/
theorem ceil_logb_dim {s : ℝ} (hs : 129 ≤ s) {n m : ℕ} (hns : (n : ℝ) ≤ s) (hm : m = ⌈Real.logb 2 s⌉₊) :
    n ≤ 2 ^ m ∧ s / 2 ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  have h2 : s ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [← Real.logb_le_iff_le_rpow one_lt_two (by linarith), hm]; exact Nat.le_ceil _
  rw [Real.rpow_natCast] at h2
  refine ⟨by exact_mod_cast hns.trans h2, ?_⟩
  have e : (2 : ℝ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel (by omega)]
  linarith

/-- Lines 758-761, the clauses on the choice `m = ⌈log₂ s⌉`, `q = e^{-4}`: `2^m ≥ n`, `D ≥ s/2`, and on the event (2.17), `ξ_I ≥ 1/2`
the smallest spacing `g_n`, and the smallest spacing in the sector of a configuration of the rest, is below `2e^{-2s} < e^{-s}`. -/
theorem finer_spacing_choice (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {s : ℝ} (hs : 129 ≤ s) {n m a : ℕ} (hns : (n : ℝ) ≤ s)
    (hm : m = ⌈Real.logb 2 s⌉₊) (hfit : a + wordLen m ≤ n) :
    n ≤ 2 ^ m ∧ s / 2 ≤ ((2 ^ (m - 1) : ℕ) : ℝ) ∧
      (∀ ω ∈ oneWordEvent γ m a hfit (Real.exp (-4) * γ ^ wordLen m / (4 * m)), ∀ ρ₀ : RestConfig (block n a (wordLen m)),
        gap (hamiltonian (mainW lam) γ ω) < 2 * Real.exp (-(2 * s)) ∧
          HasCloseLevels (sectorPart (restMag ρ₀) (hamiltonian (mainW lam) γ ω)) (2 * Real.exp (-(2 * s)))) ∧
      2 * Real.exp (-(2 * s)) < Real.exp (-s) := by
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  obtain ⟨h1, h2⟩ := ceil_logb_dim hs hns hm
  refine ⟨h1, h2, fun ω hω ρ₀ => ?_, ?_⟩
  · have hT : γ ^ wordLen m < 1 := pow_lt_one₀ hγ.le (by linarith) (by unfold wordLen; omega)
    have hq : Real.exp (-4) ^ 2 ^ (m - 1) ≤ Real.exp (-(2 * s)) := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by linarith)
    have hlt : 2 * (γ ^ wordLen m * 1 * Real.exp (-4) ^ 2 ^ (m - 1)) < 2 * Real.exp (-(2 * s)) := by
      have h3 : 0 < Real.exp (-4) ^ 2 ^ (m - 1) := by positivity
      nlinarith
    have key := hasCloseLevels_of_event (mainFamily lam) (j := m) hm8 (a := a) hfit h1 hγ (q := Real.exp (-4)) (Real.exp_pos _).le hlt
      (ω := ω) (by
        change ω ∈ oneWordEvent γ m a hfit (Real.exp (-4) * (γ ^ wordLen m * 1) / (4 * m))
        rw [mul_one]; exact hω) ρ₀
    rw [mainW_eq]; exact key
  · have e : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-s) < 1 / 2 := by
      have h4 := Real.add_one_le_exp s
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [e]; nlinarith [Real.exp_pos (-s)]

/-- Lines 743-749, the display with its first line, for the probability itself: `n ≥ 129`, `m = ⌈log₂ n⌉`, `a ≥ 0`. The probability is
positive, so the logarithm is the true one. -/
theorem neg_log_prob_spacing_le (lam : ℝ) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 ≤ a) {n m : ℕ} (hn : 129 ≤ n)
    (hm : m = ⌈Real.logb 2 (n : ℝ)⌉₊) :
    0 < (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} ∧
    -Real.log ((disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))}) ≤
        Real.log 2 + m * (2 * a + 4 + Real.log (4 * m) + wordLen m * |Real.log γ|) ∧
      Real.log 2 + m * (2 * a + 4 + Real.log (4 * m) + wordLen m * |Real.log γ|) ≤ 21 / 4 * (1 + a + |Real.log γ|) * m ^ 2 ∧
      21 / 4 * (1 + a + |Real.log γ|) * (m : ℝ) ^ 2 ≤ 15 * (1 + a + |Real.log γ|) * Real.log n ^ 2 := by
  have hs : (129 : ℝ) ≤ n := by exact_mod_cast hn
  have hm8 : 8 ≤ m := hm ▸ (ceil_logb_bounds hs).1
  have hm0 : (0 : ℝ) < m := by have : 0 < m := by omega
                               exact_mod_cast this
  have hfit : 0 + wordLen m ≤ n := hm ▸ main_word_fits hn
  have key := (half_mul_pow_le_prob_closeLevels (mainFamily lam) (j := m) hm8 (a := 0) hfit (ceil_logb_dim hs le_rfl hm).1 hγ hγ8
    (q := Real.exp (-2 * a - 4)) (δ := Real.exp (-((a + 1) * n))) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    (by
      change 2 * (γ ^ wordLen m * 1 * _) < _
      rw [mul_one]
      exact two_mul_level_lt ha hs (pow_le_one₀ hγ.le (by linarith)) hm) (fun _ => true)).1
  change 1 / 2 * (Real.exp (-2 * a - 4) * (γ ^ wordLen m * 1) / (4 * m)) ^ m ≤ _ at key
  rw [mul_one, ← mainW_eq] at key
  have h1 : 1 / 2 * (Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m)) ^ m ≤
      (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} :=
    key.trans (measureReal_mono fun ω hω => lt_of_lt_of_le hω (exp_level_le a n))
  have hx : 0 < Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m) := by positivity
  have hL : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le (by linarith))
  have e1 : Real.log (1 / 2 * (Real.exp (-2 * a - 4) * γ ^ wordLen m / (4 * m)) ^ m) =
      -(Real.log 2 + m * (2 * a + 4 + Real.log (4 * m) + wordLen m * |Real.log γ|)) := by
    rw [one_div, Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, hL]
    ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [e1] at h2
  refine ⟨lt_of_lt_of_le (by positivity) h1, by linarith, exponent_le_quadratic hm8 ha (abs_nonneg _), ?_⟩
  have h3 := ceil_logb_sq_le hs
  rw [← hm] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + a + |Real.log γ| by positivity)
  linarith

/-- Lines 708-713, the display with its middle member. Two different configurations have a last site `j` where they differ, and for it
`|∑_x 2^x (σ_x - σ'_x)| ≥ 2 (2^j - ∑_{x=1}^{j-1} 2^x) = 4`. (Site `x` of the paper has value `x - 1`.) -/
theorem last_site_bound {n : ℕ} {σ τ : Config n} (h : σ ≠ τ) :
    (∃ j : Fin n, σ j ≠ τ j ∧ ∀ x, j < x → σ x = τ x) ∧
    ∀ j : Fin n, σ j ≠ τ j → (∀ x, j < x → σ x = τ x) →
      2 * ((2 : ℤ) ^ ((j : ℕ) + 1) - ∑ x ∈ Finset.Ico 1 ((j : ℕ) + 1), 2 ^ x) ≤
          |∑ x : Fin n, (2 : ℤ) ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x))| ∧
        2 * ((2 : ℤ) ^ ((j : ℕ) + 1) - ∑ x ∈ Finset.Ico 1 ((j : ℕ) + 1), 2 ^ x) = 4 := by
  constructor
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun x => σ x ≠ τ x) id ⟨i, by simpa using hi⟩
    refine ⟨j, (Finset.mem_filter.1 hj).2, fun x hx => ?_⟩
    by_contra hne
    exact absurd (hmax x (by simpa using hne)) (not_le.2 hx)
  intro j hj hlast
  have hsum : ∑ x ∈ Finset.Ico 1 ((j : ℕ) + 1), (2 : ℤ) ^ x = ∑ x ∈ Finset.range j, 2 ^ (x + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun x => (2 : ℤ) ^ x) 0 (j : ℕ) 1]
  have hgeo : ∀ k : ℕ, ∑ x ∈ Finset.range k, (2 : ℤ) ^ (x + 1) = 2 ^ (k + 1) - 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  refine ⟨?_, by rw [hsum, hgeo]; ring⟩
  have hd : |spin (σ j) - spin (τ j)| = 2 := by
    revert hj; cases σ j <;> cases τ j <;> simp [spin]
  have hle : ∀ x : Fin n, |(2 : ℤ) ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x))| ≤ 2 * 2 ^ ((x : ℕ) + 1) := fun x => by
    rw [abs_mul, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    cases σ x <;> cases τ x <;> simp [spin]
  have hrest : |∑ x ∈ (Finset.univ : Finset (Fin n)).erase j, (2 : ℤ) ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x))| ≤
      2 * ∑ x ∈ Finset.range j, 2 ^ (x + 1) := by
    calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin n)).erase j, |(2 : ℤ) ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin n)).erase j, if (x : ℕ) < j then 2 * (2 : ℤ) ^ ((x : ℕ) + 1) else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          split_ifs with hlt
          · exact hle x
          · have hne : (x : ℕ) ≠ j := fun e => Finset.ne_of_mem_erase hx (Fin.ext e)
            rw [hlast x (Fin.lt_def.2 (by omega)), sub_self, mul_zero, abs_zero]
      _ ≤ ∑ x : Fin n, if (x : ℕ) < j then 2 * (2 : ℤ) ^ ((x : ℕ) + 1) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by split_ifs <;> positivity
      _ = ∑ x ∈ Finset.range n, if x < (j : ℕ) then 2 * (2 : ℤ) ^ (x + 1) else 0 :=
          Fin.sum_univ_eq_sum_range (fun x => if x < (j : ℕ) then 2 * (2 : ℤ) ^ (x + 1) else 0) n
      _ = _ := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := j.2; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsum]
  have h5 : |(2 : ℤ) ^ ((j : ℕ) + 1) * (spin (σ j) - spin (τ j))| = 2 * 2 ^ ((j : ℕ) + 1) := by
    rw [abs_mul, hd, abs_of_pos (by positivity)]; ring
  have h6 := abs_sub_abs_le_abs_add ((2 : ℤ) ^ ((j : ℕ) + 1) * (spin (σ j) - spin (τ j)))
    (∑ x ∈ (Finset.univ : Finset (Fin n)).erase j, (2 : ℤ) ^ ((x : ℕ) + 1) * (spin (σ x) - spin (τ x)))
  rw [h5] at h6
  linarith

/-! ### The conditional probabilities of the field event -/

/-- Given the amplitudes, the probability of the field event of disjoint words is the product of the conditional probabilities of the
`{|v_j| ≤ w_i}` (lines 685-695). -/
theorem fieldEvent_eq_prod {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ) (ξ : Interval n → unitInterval) {m a : ι → ℕ} (hd : DisjointPlaces m a)
    (hf : ∀ i, a i + wordLen (m i) ≤ n) (w : ι → ℝ) :
    fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} =
      ∏ i, ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) (m i) (a i) (hf i) j| ≤ w i} := by
  set V : (Fin n → unitInterval) → (Σ i, Fin (m i)) → ℝ := fun h k =>
    effField γ (Sum.elim h ξ : Disorder n) (m k.1) (a k.1) (hf k.1) k.2 with hV
  set μ : (Σ i, Fin (m i)) → Measure ℝ := fun k => triangular.map (fun u => u + effShift γ ξ (m k.1) (a k.1) (hf k.1) k.2) with hμ
  have hm : Measurable V := by
    refine Measurable.of_eval fun k => (measurable_effField γ _ _ (hf k.1) k.2).comp ?_
    refine Measurable.of_eval fun i => ?_
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hS : ∀ k : Σ i, Fin (m i), MeasurableSet {u : ℝ | |u| ≤ w k.1} := fun k =>
    measurableSet_le continuous_abs.measurable measurable_const
  have hmap : (fieldLaw n).map V = Measure.pi μ := map_effField_family γ ξ hd hf
  have hprob : ∀ k, IsProbabilityMeasure (μ k) := fun k => by rw [hμ]; infer_instance
  have h1 : ∀ k, fieldLaw n {h | |V h k| ≤ w k.1} = μ k {u | |u| ≤ w k.1} := fun k => by
    rw [← (measurePreserving_eval μ k).measure_preimage (hS k).nullMeasurableSet, ← hmap,
      Measure.map_apply hm (measurable_pi_apply k (hS k))]
    rfl
  have e : {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} = V ⁻¹' (univ.pi fun k => {u : ℝ | |u| ≤ w k.1}) := by
    ext h; simp [fieldEvent, Sigma.forall, hV]
  rw [e, ← Measure.map_apply hm (MeasurableSet.univ_pi hS), hmap, Measure.pi_pi, ← Finset.prod_congr rfl fun k _ => h1 k, Fintype.prod_sigma]

/-- Lines 687-692, (2.17) with its middle member: for `0 < q < 1/4`, `T = γ^{k_m}` and every value of the amplitudes `ξ`
`P(max_j |v_j| ≤ qT/(4m) | ξ) = ∏_j P(|v_j| ≤ qT/(4m) | ξ) ≥ (qT/(4m))^m`. -/
theorem event_eq_prod {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ξ : Interval n → unitInterval) {m a : ℕ} (hm : 1 ≤ m)
    (hf : a + wordLen m ≤ n) {q : ℝ} (hq : 0 < q) (hq4 : q < 1 / 4) :
    fieldLaw n {h | ∀ j, |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ q * γ ^ wordLen m / (4 * m)} =
        ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ q * γ ^ wordLen m / (4 * m)} ∧
      ENNReal.ofReal ((q * γ ^ wordLen m / (4 * m)) ^ m) ≤
        ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ q * γ ^ wordLen m / (4 * m)} := by
  have h1 := fieldEvent_eq_prod γ ξ (ι := Unit) (m := fun _ => m) (a := fun _ => a) (fun i i' h => absurd rfl h) (fun _ => hf)
    fun _ => q * γ ^ wordLen m / (4 * m)
  have h2 : fieldLaw n {h | ∀ j, |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ q * γ ^ wordLen m / (4 * m)} =
      ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m a hf j| ≤ q * γ ^ wordLen m / (4 * m)} := by
    simpa [fieldEvent] using h1
  refine ⟨h2, h2 ▸ (fieldEvent_one_bounds hγ.le hγ8 ξ m a hf (by positivity) ?_).1⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT : γ ^ wordLen m ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hT0 : 0 < γ ^ wordLen m := pow_pos hγ _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Section 4.1: the event of two words -/

/-- The parameters `v_j` contain, besides fields, only amplitudes of intervals of length one and two (lines 676, 1330). -/
theorem effField_congr {n : ℕ} (γ : ℝ) {ω ω' : Disorder n} (h1 : ∀ x, ω (Sum.inl x) = ω' (Sum.inl x))
    (h2 : ∀ I : Interval n, I.len ≤ 2 → ω (Sum.inr I) = ω' (Sum.inr I)) (m a : ℕ) (hf : a + wordLen m ≤ n) :
    effField γ ω m a hf = effField γ ω' m a hf := by
  have hl : ∀ (x ℓ : ℕ) (h0 : 0 < ℓ) (h : x + ℓ ≤ n), ℓ ≤ 2 → amplitude ω (Interval.ofStartLen x ℓ h0 h) = amplitude ω' (Interval.ofStartLen x ℓ h0 h) :=
    fun x ℓ h0 h hℓ => by
      unfold amplitude
      rw [h2 _ (by simp only [Interval.len, Interval.ofStartLen]; omega)]
  funext j
  unfold effField siteField bondCoupling field
  simp only [h1, hl _ 1 one_pos _ one_le_two, hl _ 2 two_pos _ le_rfl]

/-- Lines 1330-1336: `q = 2^{-12}γ⁸ ∈ (0, 1/4)`; the amplitudes `ξ_{I_L}`, `ξ_{I_R}`, `ξ_F` belong to three different intervals, and none of
them enters any `v_j` of the two words: the `v_j` do not change if only these three amplitudes are changed. -/
theorem pair_event_variables {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n m a r : ℕ} (hr : 0 < r) (h : a + (wordLen m + r) ≤ n)
    (hk : 0 < wordLen m) (hL : a + wordLen m ≤ n) (hR : a + r + wordLen m ≤ n) :
    (0 < (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 ∧ (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 < 1 / 4) ∧
    (Interval.ofStartLen a (wordLen m) hk hL ≠ Interval.ofStartLen (a + r) (wordLen m) hk hR ∧
      Interval.ofStartLen a (wordLen m) hk hL ≠ Interval.ofStartLen a (wordLen m + r) (by omega) h ∧
      Interval.ofStartLen (a + r) (wordLen m) hk hR ≠ Interval.ofStartLen a (wordLen m + r) (by omega) h) ∧
    ∀ ω ω' : Disorder n, (∀ c, c ≠ Sum.inr (Interval.ofStartLen a (wordLen m) hk hL) →
        c ≠ Sum.inr (Interval.ofStartLen (a + r) (wordLen m) hk hR) →
        c ≠ Sum.inr (Interval.ofStartLen a (wordLen m + r) (by omega) h) → ω c = ω' c) →
      effField γ ω m a hL = effField γ ω' m a hL ∧ effField γ ω m (a + r) hR = effField γ ω' m (a + r) hR := by
  have hk10 : 10 ≤ wordLen m := by unfold wordLen; omega
  refine ⟨⟨by positivity, ?_⟩, ⟨?_, ?_, ?_⟩, fun ω ω' hω => ?_⟩
  · exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ.le (by linarith))).trans_lt (by norm_num)
  · simp only [ne_eq, Interval.ofStartLen, Interval.ext_iff, Fin.ext_iff]; omega
  · simp only [ne_eq, Interval.ofStartLen, Interval.ext_iff, Fin.ext_iff]; omega
  · simp only [ne_eq, Interval.ofStartLen, Interval.ext_iff, Fin.ext_iff]; omega
  · have h1 : ∀ x, ω (Sum.inl x) = ω' (Sum.inl x) := fun x => hω _ (by simp) (by simp) (by simp)
    have h2 : ∀ I : Interval n, I.len ≤ 2 → ω (Sum.inr I) = ω' (Sum.inr I) := fun I hI => by
      refine hω _ ?_ ?_ ?_ <;>
      · intro e
        rw [Sum.inr.injEq] at e
        rw [e] at hI
        simp only [Interval.len, Interval.ofStartLen] at hI
        omega
    exact ⟨effField_congr γ h1 h2 m a hL, effField_congr γ h1 h2 m (a + r) hR⟩

/-- Exact probability for fields of disjoint words and different amplitudes of intervals longer than two: the ranges of the amplitudes factor out,
and what remains is the mean over the amplitudes of the product of the conditional probabilities. -/
theorem prob_fields_and_ranges_eq {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (γ : ℝ) {m a : ι → ℕ} (hd : DisjointPlaces m a)
    (hf : ∀ i, a i + wordLen (m i) ≤ n) (w : ι → ℝ) {s : κ → Interval n} (hs : Function.Injective s) (hs2 : ∀ k, 2 < (s k).len)
    {b c : κ → ℝ} (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, c k ≤ 1) :
    disorderMeasure n (fieldEvent γ m a hf w ∩ {ω | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k}) =
      (∏ k, ENNReal.ofReal (c k - b k)) *
        ∫⁻ ξ, ∏ i, ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) (m i) (a i) (hf i) j| ≤ w i} ∂ampLaw n := by
  classical
  set A : Set (Interval n → unitInterval) := {ξ | ∀ k, b k ≤ (ξ (s k) : ℝ) ∧ (ξ (s k) : ℝ) ≤ c k} with hA
  set g : (Interval n → unitInterval) → ENNReal := fun ξ => fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w} with hg
  set S : Finset (Interval n) := Finset.univ.image s with hS
  have hE := measurableSet_fieldEvent γ m a hf w
  have hgm : Measurable g := measurable_measure_prodMk_left ((measurePreserving_sumElim n).measurable hE)
  -- the two factors as functions of the selected amplitudes and of the others
  set A' : Set (S → unitInterval) := {η | ∀ k, b k ≤ (η ⟨s k, Finset.mem_image_of_mem s (Finset.mem_univ k)⟩ : ℝ) ∧
    (η ⟨s k, Finset.mem_image_of_mem s (Finset.mem_univ k)⟩ : ℝ) ≤ c k} with hA'
  have hAm' : MeasurableSet A' := by
    simp only [hA', ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    have hk : Measurable fun η : S → unitInterval => (η ⟨s k, Finset.mem_image_of_mem s (Finset.mem_univ k)⟩ : ℝ) := by fun_prop
    exact (measurableSet_le measurable_const hk).inter (measurableSet_le hk measurable_const)
  set ext : ((Sᶜ : Finset (Interval n)) → unitInterval) → Interval n → unitInterval := fun η I => if h : I ∈ Sᶜ then η ⟨I, h⟩ else 0 with hext
  have hextm : Measurable ext := by
    refine Measurable.of_eval fun I => ?_
    by_cases h : I ∈ Sᶜ
    · simp only [hext, h, dite_true]; fun_prop
    · simp only [hext, h, dite_false]; exact measurable_const
  have hgext : ∀ ξ, g ξ = g (ext fun i => ξ i) := fun ξ => by
    simp only [hg]
    congr 1
    ext h
    simp only [mem_ofPred_eq, fieldEvent]
    refine forall_congr' fun i => ?_
    rw [effField_congr γ (ω := Sum.elim h ξ) (ω' := Sum.elim h (ext fun i => ξ i)) (fun _ => rfl) fun I hI => ?_]
    have : I ∈ Sᶜ := by
      rw [Finset.mem_compl, hS, Finset.mem_image]
      rintro ⟨k, -, rfl⟩
      exact absurd (hs2 k) (not_lt.2 hI)
    simp only [Sum.elim_inr, hext, this, dite_true]
  have hX : iIndepFun (fun (I : Interval n) (ξ : Interval n → unitInterval) => ξ I) (ampLaw n) :=
    iIndepFun_pi (X := fun _ (u : unitInterval) => u) fun _ => aemeasurable_id
  have hind := hX.indepFun_finset S Sᶜ disjoint_compl_right fun I => measurable_pi_apply I
  have h1 : (fun ξ => A.indicator (1 : (Interval n → unitInterval) → ENNReal) ξ) = (A'.indicator 1) ∘ fun ξ (i : S) => ξ i := by
    funext ξ; rfl
  have h2 : g = (g ∘ ext) ∘ fun ξ (i : (Sᶜ : Finset (Interval n))) => ξ i := funext hgext
  have hAm : MeasurableSet A := 
    hAm'.preimage (f := fun (ξ : Interval n → unitInterval) (i : S) => ξ i) (Measurable.of_eval fun i => measurable_pi_apply (i : Interval n))
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (μ := ampLaw n)
    (f := fun ξ => A.indicator (1 : (Interval n → unitInterval) → ENNReal) ξ) (g := g)
    ((measurable_one.indicator hAm).aemeasurable) hgm.aemeasurable
    (by rw [h1, h2]; exact hind.comp (measurable_one.indicator hAm') (hgm.comp hextm))
  have hR : MeasurableSet {ω : Disorder n | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k} := hAm.preimage (measurable_ampVec n)
  rw [disorderMeasure_apply (hE.inter hR), ← ampLaw_ranges hs hb hc]
  have h3 : ∀ ξ, fieldLaw n {h | (Sum.elim h ξ : Disorder n) ∈ fieldEvent γ m a hf w ∩ {ω | ∀ k, b k ≤ amplitude ω (s k) ∧ amplitude ω (s k) ≤ c k}} =
      A.indicator (1 : (Interval n → unitInterval) → ENNReal) ξ * g ξ := fun ξ => by
    by_cases hξ : ξ ∈ A
    · rw [indicator_of_mem hξ, Pi.one_apply, one_mul]
      congr 1; ext h
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, hξ⟩⟩
    · rw [indicator_of_notMem hξ, zero_mul]
      refine (congrArg _ (eq_empty_of_forall_notMem fun h (hh : _ ∧ _) => hξ hh.2)).trans measure_empty
  rw [lintegral_congr h3, hprod, lintegral_indicator_one hAm]
  congr 1
  exact lintegral_congr fun ξ => fieldEvent_eq_prod γ ξ hd hf w

/-- Lines 1330-1343 and 682-692: the probability of the event of Section 4 is exactly `(1/4)(1/8)(1/2)` times the mean, over the amplitudes, of
the product of the `2m` conditional probabilities `P(|v_j| ≤ w | ξ)`, and each of these lies between `w` and `2w`. -/
theorem prob_twoWordEvent_eq {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) {m a r : ℕ} (hr : wordLen m ≤ r) (h : a + (wordLen m + r) ≤ n)
    {w : ℝ} (hw : w ≤ 1 / 4) (hL : a + wordLen m ≤ n) (hR : a + r + wordLen m ≤ n) :
    disorderMeasure n (twoWordEvent γ m a r h w) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 2) *
        ∫⁻ ξ, (∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m a hL j| ≤ w}) *
          ∏ j, fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m (a + r) hR j| ≤ w} ∂ampLaw n ∧
      ∀ (ξ : Interval n → unitInterval) (b : ℕ) (hb : b + wordLen m ≤ n) (j : Fin m),
        ENNReal.ofReal w ≤ fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m b hb j| ≤ w} ∧
          fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m b hb j| ≤ w} ≤ ENNReal.ofReal (2 * w) := by
  have hk : 10 ≤ wordLen m := by unfold wordLen; omega
  constructor
  · set s : Fin 3 → Interval n := ![Interval.ofStartLen a (wordLen m) (by omega) hL,
      Interval.ofStartLen (a + r) (wordLen m) (by omega) hR,
      Interval.ofStartLen a (wordLen m + r) (by omega) h] with hsdef
    have hinj : Function.Injective s := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [hsdef, Interval.ofStartLen, Interval.ext_iff, Fin.ext_iff] at hij ⊢ <;> omega
    have hs2 : ∀ k, 2 < (s k).len := by
      intro k
      fin_cases k <;> simp [hsdef, Interval.ofStartLen, Interval.len] <;> omega
    have hd : DisjointPlaces (fun _ : Fin 2 => m) ![a, a + r] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    have hf : ∀ i : Fin 2, (![a, a + r] : Fin 2 → ℕ) i + wordLen m ≤ n := by
      intro i; fin_cases i
      · exact hL
      · exact hR
    have key := prob_fields_and_ranges_eq γ hd hf (fun _ => w) hinj hs2 (b := ![3 / 4, 1 / 4, 1 / 2]) (c := ![1, 3 / 8, 1])
      (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    have hset : fieldEvent γ (fun _ : Fin 2 => m) ![a, a + r] hf (fun _ => w) ∩
        {ω | ∀ k, (![3 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) k ≤ amplitude ω (s k) ∧
          amplitude ω (s k) ≤ (![1, 3 / 8, 1] : Fin 3 → ℝ) k} = twoWordEvent γ m a r h w := by
      have hle : ∀ (ω : Disorder n) (I : Interval n), amplitude ω I ≤ 1 := fun ω I => (ω (Sum.inr I)).2.2
      ext ω
      simp only [fieldEvent, twoWordEvent, mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_succ, hsdef, wordAmplitude]
      simp [hle]
      tauto
    rw [hset] at key
    rw [key]
    congr 1
    · rw [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    · refine lintegral_congr fun ξ => ?_
      rw [Fin.prod_univ_two]
      rfl
  · intro ξ b hb j
    have h1 := (map_effField hγ hγ8 ξ m b hb).1
    have hc := (abs_effShift_le hγ hγ8 ξ m b hb j).1.trans (abs_effShift_le hγ hγ8 ξ m b hb j).2
    have h2 := shifted_interval_bounds (w := w) (hc.trans (by norm_num)) hw
    have hm : Measurable fun h : Fin n → unitInterval => effField γ (Sum.elim h ξ : Disorder n) m b hb := by
      refine Measurable.of_eval fun k => (measurable_effField γ _ _ hb k).comp ?_
      refine Measurable.of_eval fun i => ?_
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    have hS : MeasurableSet {u : ℝ | |u| ≤ w} := measurableSet_le continuous_abs.measurable measurable_const
    have h3 : fieldLaw n {h | |effField γ (Sum.elim h ξ : Disorder n) m b hb j| ≤ w} =
        triangular.map (fun u => u + effShift γ ξ m b hb j) {u | |u| ≤ w} := by
      rw [← (measurePreserving_eval (fun j => triangular.map (fun u => u + effShift γ ξ m b hb j)) j).measure_preimage hS.nullMeasurableSet,
        ← h1, Measure.map_apply hm (measurable_pi_apply j hS)]
      rfl
    rw [h3]; exact h2

/-- Lines 1469-1480, the display with its first line: for `k = 4m + 10`, `m ≥ 8`, `2^m ≤ r` the negative logarithm of
`2^{-2k-2} 2^{-6} (qT/(4m))^{2m}`, `q = 2^{-12}γ⁸`, `T = γ^k`, is `(2k+8) log 2 + 2m (12 log 2 + log(4m) + (k+8)|log γ|)`, at most `(25/2)(1+|log γ|) m²`,
at most `27 (1+|log γ|)(log r)²`. -/
theorem neg_log_expectation_bound {m r : ℕ} (hm : 8 ≤ m) (hr : 2 ^ m ≤ r) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    -Real.log ((2 : ℝ)⁻¹ ^ (2 * wordLen m + 2) * ((2 : ℝ)⁻¹ ^ 6 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen m / (4 * m)) ^ (2 * m))) =
        (2 * wordLen m + 8) * Real.log 2 + 2 * m * (12 * Real.log 2 + Real.log (4 * m) + (wordLen m + 8) * |Real.log γ|) ∧
      (2 * wordLen m + 8) * Real.log 2 + 2 * m * (12 * Real.log 2 + Real.log (4 * m) + (wordLen m + 8) * |Real.log γ|) ≤
        25 / 2 * (1 + |Real.log γ|) * m ^ 2 ∧
      25 / 2 * (1 + |Real.log γ|) * (m : ℝ) ^ 2 ≤ 27 * (1 + |Real.log γ|) * Real.log r ^ 2 := by
  have hm0 : (0 : ℝ) < m := by have : 0 < m := by omega
                               exact_mod_cast this
  have hL : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le hγ1)
  refine ⟨?_, exponent_le_quadratic_two hm (abs_nonneg _), ?_⟩
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, hL]
    push_cast; ring
  · have := mul_le_mul_of_nonneg_left (floor_log_sq_le hr) (show 0 ≤ 1 + |Real.log γ| by positivity)
    linarith

/-! ### Section 2.5: the volume estimate -/

open Submodule in
/-- Lines 866-869: a subspace of dimension `i` contains at most `2^i` sign vectors, they come in opposite pairs, and at most `2^{i-1}` of
the representatives `s^1, …, s^D` (none for `i = 0`, stated as `2 · # ≤ 2^i`). -/
theorem card_signs_le {m : ℕ} (hm : 1 ≤ m) (W : Submodule ℝ (Fin m → ℝ)) :
    Nat.card {s : SignVec m // sgn s ∈ W} ≤ 2 ^ Module.finrank ℝ W ∧
      (∀ s : SignVec m, sgn s ∈ W → sgn (fun i => !s i) ∈ W ∧ sgn (fun i => !s i) = -sgn s) ∧
      2 * Nat.card {j : ℕ // j ∈ Icc 1 (2 ^ (m - 1)) ∧ sgn (signSeq m j) ∈ W} ≤ 2 ^ Module.finrank ℝ W := by
  classical
  have hneg : ∀ s : SignVec m, sgn (fun i => !s i) = -sgn s := fun s => by
    funext i; cases h : s i <;> simp [sgn, spin, h]
  refine ⟨?_, fun s hs => ⟨by rw [hneg]; exact neg_mem hs, hneg s⟩, ?_⟩
  · obtain ⟨C, hC, hinj⟩ := exists_injective_coordinates W
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective (β := C → Bool) (fun s i => s.1 i) fun s s' h => ?_).trans ?_
    · refine Subtype.ext (sgn_injective (sub_eq_zero.1 (hinj _ (sub_mem s.2 s'.2) fun i hi => ?_)))
      have := congrFun h ⟨i, hi⟩
      simp only at this
      simp only [Pi.sub_apply, sgn, this, sub_self]
    · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact Nat.pow_le_pow_right two_pos hC
  · have hbij := signSeq_bijOn_aux hm
    have h1 := two_mul_card_reps_le hm W (((Finset.Icc 1 (2 ^ (m - 1))).filter fun j => sgn (signSeq m j) ∈ W).image (signSeq m)) fun s hs => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      exact ⟨hj2, hbij.mapsTo (Finset.mem_Icc.1 hj1) ⟨0, hm⟩ rfl⟩
    rw [Finset.card_image_of_injOn fun j hj j' hj' e => hbij.injOn (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1)
      (Finset.mem_Icc.1 (Finset.mem_filter.1 hj').1) e] at h1
    refine le_trans (Nat.mul_le_mul_left 2 (le_of_eq ?_)) h1
    exact Nat.subtype_card _ fun j => by simp only [Finset.mem_filter, Finset.mem_Icc, mem_Icc]

open Submodule in
/-- Lines 870-874. Order the forms `s^1·v, …, s^D·v` by absolute value (`σ`), and let `t_0, t_1, …` be the retained sign vectors (lines 859-863), counted from
zero, `x_i = |t_i·v|`, `b_0 = 0`, `b_i = 2^{i-1}`. For `i < m`: the forms of absolute value below `x_i` lie in the span of `t_0, …, t_{i-1}`; some form at a position `≤ b_i` (from zero; `≤ b_i + 1` from one) is outside the span of
`t_0, …, t_{i-1}`, and every form at a position strictly after the first `b_i` ones has absolute value at least `x_i`. -/
theorem retained_le_later {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t : ℕ → SignVec m} (ht : ∀ i < m,
    sgn (t i) ∉ span ℝ ((fun j => sgn (t j)) '' Iio i) ∧
      ∀ s : SignVec m, sgn s ∉ span ℝ ((fun j => sgn (t j)) '' Iio i) → |signDot (t i) v| ≤ |signDot s v|)
    {σ : Equiv.Perm (Fin (2 ^ (m - 1)))} (hσ : Monotone fun p => |signDot (signSeq m (σ p + 1)) v|) {i : ℕ} (hi : i < m) :
    (∀ s : SignVec m, |signDot s v| < |signDot (t i) v| → sgn s ∈ span ℝ ((fun j => sgn (t j)) '' Iio i)) ∧
      (∃ p : Fin (2 ^ (m - 1)), (p : ℕ) ≤ (if i = 0 then 0 else 2 ^ (i - 1)) ∧
        sgn (signSeq m (σ p + 1)) ∉ span ℝ ((fun j => sgn (t j)) '' Iio i)) ∧
      ∀ p : Fin (2 ^ (m - 1)), (if i = 0 then 0 else 2 ^ (i - 1)) ≤ (p : ℕ) → |signDot (t i) v| ≤ |signDot (signSeq m (σ p + 1)) v| := by
  set b := if i = 0 then 0 else 2 ^ (i - 1) with hb
  have hbD : b < 2 ^ (m - 1) := by
    rw [hb]; split_ifs with h0
    · positivity
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbij := signSeq_bijOn_aux hm
  have hmem : ∀ q : Fin (2 ^ (m - 1)), (q : ℕ) + 1 ∈ Icc 1 (2 ^ (m - 1)) := fun q => ⟨by omega, q.2⟩
  set W := span ℝ ((fun j => sgn (t j)) '' Iio i) with hW
  have hdim : Module.finrank ℝ W ≤ i := by
    have hf : ((fun j => sgn (t j)) '' Iio i) = ((Finset.range i).image fun j => sgn (t j) : Finset (Fin m → ℝ)) := by
      ext; simp
    rw [hW, hf]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (Finset.card_range i).le)
  have hex : ∃ p : Fin (2 ^ (m - 1)), (p : ℕ) ≤ b ∧ sgn (signSeq m (σ p + 1)) ∉ W := by
    by_contra hno
    push Not at hno
    have h1 := two_mul_card_reps_le hm W ((Finset.Iic (⟨b, hbD⟩ : Fin (2 ^ (m - 1)))).image fun p => signSeq m (σ p + 1)) fun s hs => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨hno q (Fin.le_def.1 (Finset.mem_Iic.1 hq)), hbij.mapsTo (hmem _) ⟨0, hm⟩ rfl⟩
    rw [Finset.card_image_of_injective _ fun q q' h => by
      have := hbij.injOn (hmem _) (hmem _) h
      exact σ.injective (Fin.ext (by omega)), Fin.card_Iic] at h1
    have h2 := h1.trans (Nat.pow_le_pow_right two_pos hdim)
    simp only at h2
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0] at h2; omega
    · have h4 : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel h0]
      rw [hb, ite_eq_right h0.ne'] at h2
      omega
  refine ⟨fun s hs => by_contra fun hn => absurd ((ht i hi).2 s hn) (not_le.2 hs), hex, fun p hp => ?_⟩
  obtain ⟨p₀, h1, h2⟩ := hex
  exact ((ht i hi).2 _ h2).trans (hσ (Fin.le_def.2 (h1.trans hp)))

/-- Lines 897-901: the derivative of `(r_1, …, r_{m-1}, y) ↦ (x_1, …, x_m)` is upper triangular with diagonal entries `x_2, …, x_m, 1`; its Jacobian is
`∏_{i=2}^m x_i = y^{m-1} ∏_{i=1}^{m-1} r_i^{i-1}`. Here `m = M + 1`, indices are counted from zero, `y = z_M`. -/
theorem coneDeriv_diagonal (M : ℕ) (z : Fin (M + 1) → ℝ) :
    (∀ i j, j < i → LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i j = 0) ∧
      (∀ i : Fin M, LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i.castSucc i.castSucc = coneMap M z i.succ) ∧
      LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) (Fin.last M) (Fin.last M) = 1 ∧
      (coneDeriv M z).det = ∏ i : Fin M, coneMap M z i.succ ∧
      ∏ i : Fin M, coneMap M z i.succ = z (Fin.last M) ^ M * ∏ i : Fin M, z i.castSucc ^ (i : ℕ) := by
  have hent : ∀ i j, LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i j =
      if i ≤ j then ∏ l ∈ (Finset.Ici i).erase j, z l else 0 := by
    intro i j
    rw [LinearMap.toMatrix'_apply]
    have h : coneDeriv M z (Pi.single j 1) i =
        ∑ j' ∈ Finset.Ici i, (∏ l ∈ (Finset.Ici i).erase j', z l) * (Pi.single j 1 : Fin (M + 1) → ℝ) j' := by
      simp [coneDeriv]
    refine h.trans ?_
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_Ici]
  have h1 : ∀ i j, j < i → LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i j = 0 := fun i j hij => by
    rw [hent, ite_eq_right (not_le.2 hij)]
  have h2 : ∀ i : Fin M, LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) i.castSucc i.castSucc =
      coneMap M z i.succ := fun i => by
    rw [hent, ite_eq_left le_rfl, coneMap]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext l; simp only [Finset.mem_erase, Finset.mem_Ici, Fin.le_def, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have h3 : LinearMap.toMatrix' (coneDeriv M z : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ)) (Fin.last M) (Fin.last M) = 1 := by
    rw [hent, ite_eq_left le_rfl]
    refine Finset.prod_eq_one fun l hl => ?_
    simp only [Finset.mem_erase, Finset.mem_Ici, Fin.le_def, ne_eq, Fin.ext_iff, Fin.val_last] at hl
    omega
  have h4 : (coneDeriv M z).det = ∏ i : Fin M, coneMap M z i.succ := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular fun i j hij => h1 i j hij, Fin.prod_univ_castSucc, h3,
      mul_one]
    exact Finset.prod_congr rfl fun i _ => h2 i
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [← h4, det_coneDeriv, Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.val_last, Fin.val_castSucc]

/-- Lines 914-915: `i 2^{-i}` is nonincreasing for `i ≥ 1` and strictly decreasing for `i ≥ 2`. -/
theorem mul_two_pow_neg_antitone :
    AntitoneOn (fun i : ℕ => (i : ℝ) * (2 : ℝ)⁻¹ ^ i) (Ici 1) ∧ StrictAntiOn (fun i : ℕ => (i : ℝ) * (2 : ℝ)⁻¹ ^ i) (Ici 2) := by
  have step : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (i + 1) = (i : ℝ) * (2 : ℝ)⁻¹ ^ i - ((i : ℝ) - 1) / 2 * (2 : ℝ)⁻¹ ^ i := fun i => by
    rw [pow_succ]; push_cast; ring
  have hp : ∀ i : ℕ, (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := fun i => by positivity
  constructor
  · intro i hi j _ hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ici.1 hi).trans hj
      refine le_trans ?_ (ih ((mem_Ici.1 hi).trans hj))
      simp only [step]
      have := mul_nonneg (show 0 ≤ ((j : ℝ) - 1) / 2 by linarith) (hp j).le
      linarith
  · intro i hi j _ hij
    induction j, hij using Nat.le_induction with
    | base =>
      have h1 : (2 : ℝ) ≤ i := by exact_mod_cast hi
      simp only [Nat.succ_eq_add_one, step]
      have := mul_pos (show 0 < ((i : ℝ) - 1) / 2 by linarith) (hp i)
      linarith
    | succ j hj ih =>
      have h2 : 2 ≤ j := (mem_Ici.1 hi).trans ((Nat.le_succ i).trans hj)
      have h1 : (2 : ℝ) ≤ j := by exact_mod_cast h2
      refine lt_trans ?_ (ih h2)
      simp only [step]
      have := mul_pos (show 0 < ((j : ℝ) - 1) / 2 by linarith) (hp j)
      linarith

/-! ### Section 3.1: the rotations -/

/-- Lines 947-951, (3.2) with its middle member: for a word interval, `k = k_m`,
`P(B_I) ≤ ∑_{s ≠ s'} P(|(s-s')·v| < γ^{k/2}) ≤ 4^m γ^{k/2} ≤ γ^{k/3}`; the sum is over ordered pairs. -/
theorem prob_badEvent_le_sum {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (I : Interval n) {m : ℕ} (hm : 8 ≤ m) (h : I.len = wordLen m)
    (hf : (I.first : ℕ) + wordLen m ≤ n) :
    disorderMeasure n (badEvent γ I) ≤ ∑ p : {p : SignVec m × SignVec m // p.1 ≠ p.2},
        disorderMeasure n {ω | |signDot p.1.1 (effField γ ω m I.first hf) - signDot p.1.2 (effField γ ω m I.first hf)| < γ ^ ((wordLen m : ℝ) / 2)} ∧
      ∑ p : {p : SignVec m × SignVec m // p.1 ≠ p.2},
        disorderMeasure n {ω | |signDot p.1.1 (effField γ ω m I.first hf) - signDot p.1.2 (effField γ ω m I.first hf)| < γ ^ ((wordLen m : ℝ) / 2)} ≤
          ENNReal.ofReal (4 ^ m * γ ^ ((wordLen m : ℝ) / 2)) ∧
      ENNReal.ofReal (4 ^ m * γ ^ ((wordLen m : ℝ) / 2)) ≤ ENNReal.ofReal (γ ^ ((wordLen m : ℝ) / 3)) := by
  have hε : 0 ≤ γ ^ ((wordLen m : ℝ) / 2) := (Real.rpow_pos_of_pos hγ _).le
  refine ⟨?_, ?_, ENNReal.ofReal_le_ofReal (four_pow_mul_rpow_le hγ hγ8 m).2.2⟩
  · rw [badEvent_eq γ I hm h]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
  · refine (Finset.sum_le_sum fun p _ => prob_signDot_sub_lt_le γ m I.first hf p.2 hε).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 4 = ((4 : ℕ) : ENNReal) by norm_num, ← Nat.cast_pow]
    refine Nat.cast_le.2 ((Finset.card_le_univ _).trans ((Fintype.card_subtype_le _).trans_eq ?_))
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
    norm_num

open Matrix in
open scoped Matrix.Norms.L2Operator in
/-- Lines 985-991, the display with its two middle members, `g = γ^{k/2}` off `B_I`:
`(g - t) ‖(1-|s⟩⟨s|)U_I|s⟩‖ ≤ ‖(D⁰ - μ_s)(1-|s⟩⟨s|)U_I|s⟩‖ = t ‖(1-|s⟩⟨s|) V U_I|s⟩‖ ≤ t`. Here `offPart s u = (1-|s⟩⟨s|)u` (`offPart_eq`) and
`normSqVec u = ‖u‖²`. -/
theorem offPart_rotU_chain {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t g : ℝ} (ht : 0 ≤ t) (hgt : t ≤ g)
    (hg : ∀ s s' : SignVec m, s' ≠ s → g ≤ |signDot s' v - signDot s v|) (s : SignVec m) :
    (g - t) * √(normSqVec (offPart s (rotU v t *ᵥ ket s))) ≤
        √(normSqVec (((diagonal fun s' => (signDot s' v : ℂ)) - (rotMu v t s : ℂ) • (1 : Matrix (SignVec m) (SignVec m) ℂ)) *ᵥ
          offPart s (rotU v t *ᵥ ket s))) ∧
      √(normSqVec (((diagonal fun s' => (signDot s' v : ℂ)) - (rotMu v t s : ℂ) • (1 : Matrix (SignVec m) (SignVec m) ℂ)) *ᵥ
          offPart s (rotU v t *ᵥ ket s))) = t * √(normSqVec (offPart s (opV m *ᵥ (rotU v t *ᵥ ket s)))) ∧
      t * √(normSqVec (offPart s (opV m *ᵥ (rotU v t *ᵥ ket s)))) ≤ t := by
  set u := rotU v t *ᵥ ket s with hu
  have hK : opK v t *ᵥ u = ((rotMu v t s : ℝ) : ℂ) • u := by
    rw [hu, mulVec_mulVec, opK_mul_rotU, ← mulVec_mulVec, diagonal_mulVec_ket, mulVec_smul]
  have h1 : ∀ i, ((signDot i v - rotMu v t s : ℝ) : ℂ) * u i = -((t : ℂ) * (opV m *ᵥ u) i) := fun i => by
    have h := congrFun hK i
    unfold opK at h
    rw [add_mulVec, smul_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    push_cast
    linear_combination h
  have hD : ∀ i, (((diagonal fun s' => (signDot s' v : ℂ)) - (rotMu v t s : ℂ) • (1 : Matrix (SignVec m) (SignVec m) ℂ)) *ᵥ offPart s u) i =
      ((signDot i v - rotMu v t s : ℝ) : ℂ) * offPart s u i := fun i => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have h2 : normSqVec (((diagonal fun s' => (signDot s' v : ℂ)) - (rotMu v t s : ℂ) • (1 : Matrix (SignVec m) (SignVec m) ℂ)) *ᵥ offPart s u) =
      t ^ 2 * normSqVec (offPart s (opV m *ᵥ u)) := by
    unfold normSqVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD]
    unfold offPart
    split_ifs with hi
    · simp
    · rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow]
  refine ⟨?_, by rw [h2, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht], ?_⟩
  · have h3 : (g - t) * √(normSqVec (offPart s u)) = √((g - t) ^ 2 * normSqVec (offPart s u)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h3]
    refine Real.sqrt_le_sqrt ?_
    unfold normSqVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hD, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hi : i = s
    · simp [offPart, hi]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_abs_signDot_sub_rotMu hm ht hg hi) 2) (sq_nonneg _)
  · refine mul_le_of_le_one_right ht (Real.sqrt_le_one.2 ?_)
    calc normSqVec (offPart s (opV m *ᵥ u)) ≤ normSqVec (opV m *ᵥ u) := by
          unfold normSqVec offPart
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · simp
          · exact le_rfl
      _ ≤ ‖opV m‖ ^ 2 * normSqVec u := normSqVec_mulVec_le _ _
      _ ≤ 1 := by rw [hu, normSqVec_rotU, mul_one]; exact pow_le_one₀ (norm_nonneg _) (norm_opV_le hm)

end SpinCorrelations

end
