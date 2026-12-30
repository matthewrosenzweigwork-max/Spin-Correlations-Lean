module

public import SpinCorrelations.Lib.Rot.MainInput
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Interval_card_sites

/-! Remark 4.1, lines 1651-1672: conditioning on `E_n` can raise the expected number of covered sites of `D_n` by order
`(log n)^{2/α}`. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {n : ℕ} {γ c α a : ℝ}

/-- The event `E_n` is the event of two words at `0` and `r`. -/
theorem resonanceEvent_eq (γ : ℝ) (h : 0 + (wordLen (Nat.log 2 (obstructionDist n)) + obstructionDist n) ≤ n) :
    resonanceEvent γ n = twoWordEvent γ (Nat.log 2 (obstructionDist n)) 0 (obstructionDist n) h
      (fieldWindow γ (Nat.log 2 (obstructionDist n))) := by
  ext ω
  constructor
  · rintro ⟨hL, hR, h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, ⟨by simpa only [Nat.zero_add] using h2, by simpa only [Nat.zero_add] using h3⟩, ?_⟩, h5,
      by simpa only [Nat.zero_add] using h6⟩
    simpa only [Nat.add_comm (wordLen _) (obstructionDist n)] using h4
  · rintro ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5, h6⟩
    refine ⟨by omega, by omega, h1, by simpa only [Nat.zero_add] using h2, by simpa only [Nat.zero_add] using h3, ?_, h5,
      by simpa only [Nat.zero_add] using h6⟩
    simpa only [Nat.add_comm (wordLen _) (obstructionDist n)] using h4

/-- Lines 1655-1660: `P(E_n^-) ≤ (2qT/(4m))^m`, because the conditional densities of the `v_j` are at most one. -/
theorem prob_leftWordEvent_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hr : 256 ≤ obstructionDist n) :
    (disorderMeasure n).real (leftWordEvent γ n) ≤
      (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) := by
  have h1 := obstructionDist_add_le (n := n) (by omega)
  have h2 := fieldWindow_mem hγ (by linarith) (m := Nat.log 2 (obstructionDist n)) (by have := eight_le_log hr; omega)
  set m := Nat.log 2 (obstructionDist n) with hm
  have hf : 0 + wordLen m ≤ n := by
    have h3 : obstructionWordLen n = wordLen m := rfl
    omega
  have h3 := (prob_fields_and_ranges hγ.le hγ8 (ι := Unit) (κ := Unit) (m := fun _ => m) (a := fun _ => 0)
    (fun i i' h => absurd rfl h) (fun _ => hf) (w := fun _ => fieldWindow γ m) (fun _ => h2.1.le) (fun _ => h2.2)
    (s := fun _ => Interval.ofStartLen 0 (wordLen m) (by unfold wordLen; omega) hf)
    (fun _ _ _ => rfl) (b := fun _ => 3 / 4) (c := fun _ => 1) (fun _ => by norm_num)
    (fun _ => by norm_num) fun _ => le_rfl).2
  have h4 : 0 ≤ (2 * fieldWindow γ m) ^ m := pow_nonneg (by linarith [h2.1]) _
  refine (measureReal_mono ?_).trans (h3.trans ?_)
  · rintro ω ⟨h, h5, h6⟩
    exact ⟨fun _ j => h6 j, fun _ => ⟨h5, (ω _).2.2⟩⟩
  · simp only [Finset.univ_unique, Finset.prod_singleton]
    linarith

theorem log_le_two_mul_log {n : ℕ} (hn : 129 ≤ n) (hr : 256 ≤ obstructionDist n) :
    Real.log n ≤ 2 * (Nat.log 2 (obstructionDist n) : ℝ) := by
  have h1 := (le_two_mul_obstructionDist hn).1
  have h2 := Nat.lt_pow_succ_log_self one_lt_two (obstructionDist n)
  have h8 := eight_le_log hr
  set m := Nat.log 2 (obstructionDist n)
  have h3 : n ≤ 2 ^ (m + 2) := by rw [pow_succ]; omega
  have h4 : Real.log n ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast h3)
  rw [Real.log_pow] at h4
  have h5 := Real.log_two_lt_d9
  have h6 : (8 : ℝ) ≤ m := by exact_mod_cast h8
  push_cast at h4
  nlinarith

/-- Lines 1658-1660, with `b₀ = |log γ|`: `(qT/(2m))^m ≤ e^{-b₀ (log n)²}`, because `T = γ^{4m+10}` and `log n ≤ 2m`. -/
theorem two_mul_fieldWindow_pow_le (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hn : 129 ≤ n) (hr : 256 ≤ obstructionDist n) :
    (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) ≤
      Real.exp (-(|Real.log γ| * Real.log n ^ 2)) := by
  have h1 := log_le_two_mul_log hn hr
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h8 := eight_le_log hr
  set m := Nat.log 2 (obstructionDist n)
  have hm : (8 : ℝ) ≤ m := by exact_mod_cast h8
  have hL : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le (by linarith))
  have h2 : 2 * fieldWindow γ m ≤ γ ^ (4 * m) := by
    have h3 : γ ^ wordLen m = γ ^ (4 * m) * γ ^ 10 := by unfold wordLen; rw [pow_add]
    have h4 : 0 ≤ γ ^ (4 * m) := by positivity
    have h5 : (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ 10 ≤ 1 * 1 * 1 := by
      gcongr
      · norm_num
      · exact pow_le_one₀ hγ.le (by linarith)
      · exact pow_le_one₀ hγ.le (by linarith)
    unfold fieldWindow
    rw [h3, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc 2 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * (γ ^ (4 * m) * γ ^ 10))
        = γ ^ (4 * m) * (2 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ 10)) := by ring
      _ ≤ γ ^ (4 * m) * (4 * m) := mul_le_mul_of_nonneg_left (by linarith) h4
  have h3 : 0 ≤ 2 * fieldWindow γ m := by unfold fieldWindow; positivity
  calc _ ≤ (γ ^ (4 * m)) ^ m := pow_le_pow_left₀ h3 h2 _
    _ = Real.exp (-(|Real.log γ| * (4 * m * m))) := by
        rw [← pow_mul, ← Real.exp_log (pow_pos hγ (4 * m * m)), Real.log_pow, hL]
        push_cast
        ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
        nlinarith

/-- `E_n^-` uses the disorder in `[1, k]` only. -/
theorem measurableSet_leftWordEvent {S : Finset (Fin n)} (hf : 0 + obstructionWordLen n ≤ n)
    (hS : (Interval.ofStartLen 0 (obstructionWordLen n) (by unfold obstructionWordLen wordLen; omega) hf).sites ⊆ S) :
    MeasurableSet[disorderSigma S] (leftWordEvent γ n) := by
  set m := Nat.log 2 (obstructionDist n) with hm
  set I : Interval n := Interval.ofStartLen 0 (wordLen m) (by unfold wordLen; omega) hf with hI
  have h1 : leftWordEvent γ n = {ω | 3 / 4 ≤ amplitude ω I} ∩ ⋂ j, {ω | |effField γ ω m 0 hf j| ≤ fieldWindow γ m} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨hf, h2, h3⟩⟩
  rw [h1]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => ?_)
  · have h2 : Measurable[disorderSigma S] fun ω : Disorder n => amplitude ω I :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le I hS le_rfl))
    exact h2 measurableSet_Ici
  · have h2 : Measurable[disorderSigma S] fun ω : Disorder n => effField γ ω m 0 hf j :=
      Measurable.mono (measurable_effField_disorderSigma γ m I (Interval.len_ofStartLen _ _) hf j) (disorderSigma_mono hS) le_rfl
    exact (continuous_abs.measurable.comp h2) measurableSet_Iic

/-- The sites `[1, L]`. -/
def firstSites (n L : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => (x : ℕ) < L

theorem card_filter_Ico (p q : ℕ) (hq : q ≤ n) :
    (Finset.univ.filter fun x : Fin n => p ≤ (x : ℕ) ∧ (x : ℕ) < q).card = q - p := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩

theorem mem_coveredSites {B : Interval n → Set (Disorder n)} {ω : Disorder n} {x : Fin n} :
    x ∈ coveredSites B ω ↔ ∃ I : Interval n, ω ∈ B I ∧ x ∈ I.sites := by simp [coveredSites]

/-- The sites covered by the single event attached to `[1, L]`. -/
theorem coveredSites_singleEvent {L : ℕ} (hL : 0 < L) (hLn : L ≤ n) (E : Set (Disorder n)) (ω : Disorder n) :
    (ω ∈ E → coveredSites (singleEvent L E) ω = firstSites n L) ∧ (ω ∉ E → coveredSites (singleEvent L E) ω = ∅) := by
  constructor
  · intro h
    ext x
    rw [mem_coveredSites, firstSites, Finset.mem_filter]
    simp only [singleEvent, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨I, ⟨h1, h2, _⟩, h3⟩
      rw [Interval.mem_sites] at h3
      have := I.last_eq
      omega
    · intro hx
      refine ⟨Interval.ofStartLen 0 L hL (by omega), ⟨rfl, Interval.len_ofStartLen _ _, h⟩, ?_⟩
      rw [Interval.mem_sites]
      simp only [Interval.ofStartLen]
      omega
  · intro h
    ext x
    simp [coveredSites, singleEvent, h]

/-- The single event `B_{[1,L]} = E_n^-` satisfies (1.8) if `P(E_n^-) ≤ γ^{c L^α}` and `[1,k] ⊆ [1,L]`, lines 1661-1667. -/
theorem coverCondition_singleEvent (hγ : 0 < γ) {L : ℕ} (hk : obstructionWordLen n ≤ L)
    (hP : (disorderMeasure n).real (leftWordEvent γ n) ≤ γ ^ (c * (L : ℝ) ^ α)) :
    CoverCondition γ α c (singleEvent L (leftWordEvent γ n)) := by
  have key (I : Interval n) : ((I.first : ℕ) = 0 ∧ I.len = L ∧ singleEvent L (leftWordEvent γ n) I = leftWordEvent γ n) ∨
      singleEvent L (leftWordEvent γ n) I = ∅ := by
    by_cases h : (I.first : ℕ) = 0 ∧ I.len = L
    · exact Or.inl ⟨h.1, h.2, by ext ω; simp [singleEvent, h.1, h.2]⟩
    · refine Or.inr ?_
      ext ω
      simp only [singleEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
  constructor
  · intro I
    rcases key I with ⟨h1, h2, h3⟩ | h3
    · rw [h3]
      have h4 := I.last_eq
      have h5 := I.last.isLt
      have h6 : 0 < I.len := by rw [← Interval.card_sites]; exact Finset.card_pos.2 ⟨_, I.first_mem_sites⟩
      refine measurableSet_leftWordEvent (by omega) fun x hx => ?_
      rw [Interval.mem_sites] at hx ⊢
      simp only [Interval.ofStartLen] at hx
      omega
    · rw [h3]; exact @MeasurableSet.empty _ (disorderSigma I.sites)
  · intro I
    rcases key I with ⟨h1, h2, h3⟩ | h3
    · rw [h3, h2]; exact hP
    · rw [h3, measureReal_empty]; positivity

/-- The two expectations, lines 1667-1672: `E|𝓡_n| = L P(E_n^-)` and `E[|D_n ∩ 𝓡_n| | E_n] = L - k`. -/
theorem integrals_singleEvent {L : ℕ} (hk : obstructionWordLen n < L) (hr : L < obstructionDist n)
    (hE : MeasurableSet (leftWordEvent γ n)) (hE' : MeasurableSet (resonanceEvent γ n))
    (hs : resonanceEvent γ n ⊆ leftWordEvent γ n) (h0 : disorderMeasure n (resonanceEvent γ n) ≠ 0) :
    ∫ ω, ((coveredSites (singleEvent L (leftWordEvent γ n)) ω).card : ℝ) ∂disorderMeasure n =
        L * (disorderMeasure n).real (leftWordEvent γ n) ∧
      ∫ ω, ((middleSites n 0 ∩ coveredSites (singleEvent L (leftWordEvent γ n)) ω).card : ℝ)
        ∂(disorderMeasure n)[|resonanceEvent γ n] = (L : ℝ) - obstructionWordLen n := by
  have hrn : obstructionDist n ≤ n := by unfold obstructionDist; omega
  have hc := coveredSites_singleEvent (n := n) (L := L) (by omega) (by omega) (leftWordEvent γ n)
  constructor
  · have h1 : (fun ω => ((coveredSites (singleEvent L (leftWordEvent γ n)) ω).card : ℝ)) =
        (leftWordEvent γ n).indicator fun _ => (L : ℝ) := by
      funext ω
      by_cases h : ω ∈ leftWordEvent γ n
      · rw [Set.indicator_of_mem h, (hc ω).1 h]
        have := card_filter_Ico (n := n) 0 L (by omega)
        simp only [Nat.zero_le, true_and, Nat.sub_zero] at this
        exact_mod_cast this
      · rw [Set.indicator_of_notMem h, (hc ω).2 h]; simp
    rw [h1, integral_indicator_const _ hE, smul_eq_mul, mul_comm]
  · have := cond_isProbabilityMeasure h0
    have h1 : ∀ᵐ ω ∂(disorderMeasure n)[|resonanceEvent γ n],
        ((middleSites n 0 ∩ coveredSites (singleEvent L (leftWordEvent γ n)) ω).card : ℝ) = (L : ℝ) - obstructionWordLen n := by
      filter_upwards [ae_cond_mem hE'] with ω hω
      rw [(hc ω).1 (hs hω), ← Nat.cast_sub hk.le]
      congr 1
      rw [← card_filter_Ico (n := n) (obstructionWordLen n) L (by omega)]
      congr 1
      ext x
      simp only [middleSites, firstSites, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]

/-! ### Limits -/

theorem tendsto_log_rpow (hα0 : 0 < α) : Tendsto (fun n : ℕ => Real.log n ^ (2 / α)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Lines 1652-1653, 1669-1671: with `L = ⌊a(log n)^{2/α}⌋`, `L P(E_n^-) → 0` and `(L - k)/(log n)^{2/α} → a`. -/
theorem conditioning_limits (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) * (disorderMeasure n).real (leftWordEvent γ n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ((⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) - obstructionWordLen n) / Real.log n ^ (2 / α)) atTop (𝓝 a) := by
  obtain ⟨_, n₁, hn₁⟩ := exists_obstruction_threshold one_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : 0 < |Real.log γ| := abs_log_pos hγ (by linarith)
  constructor
  · have h1 : Tendsto (fun n : ℕ => a * (Real.log n ^ (2 / α) * Real.exp (-|Real.log γ| * Real.log n))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / α) _ hL).comp hlog).const_mul a
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop (max n₁ 129), hlog.eventually_ge_atTop 1] with n hn hn1
    have hr := (hn₁ n (le_of_max_le_left hn)).1
    have h2 := (prob_leftWordEvent_le hγ hγ8 hr).trans (two_mul_fieldWindow_pow_le hγ hγ8 (le_of_max_le_right hn) hr)
    have h3 : (0 : ℝ) ≤ a * Real.log n ^ (2 / α) := by positivity
    calc _ ≤ (a * Real.log n ^ (2 / α)) * Real.exp (-|Real.log γ| * Real.log n) := by
          refine mul_le_mul (Nat.floor_le h3) (h2.trans (Real.exp_le_exp.2 ?_)) measureReal_nonneg h3
          have h4 : |Real.log γ| * Real.log n ≤ |Real.log γ| * Real.log n ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) hL.le
          linarith
      _ = _ := by ring
  · have h1 : Tendsto (fun n : ℕ => (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) / Real.log n ^ (2 / α)) atTop (𝓝 a) :=
      (tendsto_nat_floor_mul_div_atTop ha.le).comp (tendsto_log_rpow hα0)
    have h2 : Tendsto (fun n : ℕ => (obstructionWordLen n : ℝ) / Real.log n ^ (2 / α)) atTop (𝓝 0) := by
      have h3 : 0 < 2 / α - 1 := by rw [sub_pos, lt_div_iff₀ hα0]; linarith
      have h4 : Tendsto (fun n : ℕ => 22 * Real.log n ^ (-(2 / α - 1))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop h3).comp hlog).const_mul 22
      refine squeeze_zero' ?_ ?_ h4
      · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
        positivity
      · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
        have h5 : (obstructionWordLen n : ℝ) ≤ 22 * Real.log n := by
          have h6 : obstructionWordLen n ≤ 4 * Nat.clog 2 n + 10 := by
            have h7 : Nat.log 2 (obstructionDist n) ≤ Nat.clog 2 n :=
              (Nat.log_mono_right (by unfold obstructionDist; omega)).trans (Nat.log_le_clog 2 n)
            unfold obstructionWordLen wordLen
            omega
          have h7 : (obstructionWordLen n : ℝ) ≤ 4 * Nat.clog 2 n + 10 := by exact_mod_cast h6
          linarith [clog_le_three_mul_log hn]
        have h8 : 0 < Real.log n := by linarith
        rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add h8, show -(2 / α - 1) + 2 / α = 1 by ring, Real.rpow_one]
        exact h5
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    exact h3.congr fun n => (sub_div _ _ _).symm

/-- Lines 1661-1672: for large `n`, `k < L < r`, `E_n ⊆ E_n^-`, the single event satisfies (1.8), and the two expectations
are `L P(E_n^-)` and `L - k`. -/
theorem conditioning_eventually (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    (hab : c * |Real.log γ| * a ^ α < |Real.log γ|) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let L := ⌊a * Real.log n ^ (2 / α)⌋₊
      let B : Interval n → Set (Disorder n) := singleEvent L (leftWordEvent γ n)
      obstructionWordLen n < L ∧ L < obstructionDist n ∧ resonanceEvent γ n ⊆ leftWordEvent γ n ∧ CoverCondition γ α c B ∧
        ∫ ω, ((coveredSites B ω).card : ℝ) ∂disorderMeasure n = L * (disorderMeasure n).real (leftWordEvent γ n) ∧
        0 < (disorderMeasure n).real (resonanceEvent γ n) ∧
        ∫ ω, ((middleSites n 0 ∩ coveredSites B ω).card : ℝ) ∂(disorderMeasure n)[|resonanceEvent γ n] =
          (L : ℝ) - obstructionWordLen n := by
  obtain ⟨hfit, n₁, hn₁⟩ := exists_obstruction_threshold one_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, 0 < ((⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) - obstructionWordLen n) / Real.log n ^ (2 / α) :=
    (conditioning_limits hγ hγ8 hα0 hα1 ha).2.eventually_const_lt ha
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log n ^ (2 / α) ≤ 1 / (4 * a) * n := by
    have h3 := ((isLittleO_log_rpow_rpow_atTop (2 / α) one_pos).comp_tendsto tendsto_natCast_atTop_atTop).def
      (show 0 < 1 / (4 * a) by positivity)
    filter_upwards [h3] with n hn
    simp only [Function.comp_apply, Real.rpow_one] at hn
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.and (h2.and (hlog.eventually_ge_atTop 1)))
  refine ⟨max n₀ (max n₁ 129), fun n hn => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hn₀ n (le_of_max_le_left hn)
  have hn129 : 129 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  obtain ⟨hr, -, hr2⟩ := hn₁ n (le_of_max_le_left (le_of_max_le_right hn))
  have hG : 0 < Real.log n ^ (2 / α) := Real.rpow_pos_of_pos (by linarith) _
  have hLle : (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) ≤ a * Real.log n ^ (2 / α) := Nat.floor_le (by positivity)
  intro L B
  have hk : obstructionWordLen n < L := by
    have h6 := (div_pos_iff_of_pos_right hG).1 h3
    exact_mod_cast sub_pos.1 h6
  have hLr : L < obstructionDist n := by
    have h6 : (L : ℝ) ≤ n / 4 := by
      refine hLle.trans ?_
      calc a * Real.log n ^ (2 / α) ≤ a * (1 / (4 * a) * n) := mul_le_mul_of_nonneg_left h4 ha.le
        _ = n / 4 := by field_simp
    have h7 : (n : ℝ) ≤ 2 * obstructionDist n := by exact_mod_cast hr2
    have h8 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (L : ℝ) < obstructionDist n := by linarith
    exact_mod_cast this
  have hrn : obstructionDist n ≤ n := by unfold obstructionDist; omega
  have hf : 0 + (wordLen (Nat.log 2 (obstructionDist n)) + obstructionDist n) ≤ n := by
    have := hfit n (by omega)
    unfold obstructionWordLen at this
    omega
  have hs : resonanceEvent γ n ⊆ leftWordEvent γ n := fun ω ⟨hL, _, h6, _, _, _, h7, _⟩ => ⟨hL, h6, h7⟩
  have hw := fieldWindow_mem hγ (by linarith) (m := Nat.log 2 (obstructionDist n)) (by have := eight_le_log hr; omega)
  have hpos : 0 < (disorderMeasure n).real (resonanceEvent γ n) := by
    rw [resonanceEvent_eq γ hf]
    refine lt_of_lt_of_le ?_ (prob_twoWordEvent hγ.le hγ8 (by have := (obstruction_positions hr).1; exact this.le) hf hw.1.le hw.2).1
    exact mul_pos (by norm_num) (pow_pos hw.1 _)
  have h0 : disorderMeasure n (resonanceEvent γ n) ≠ 0 := fun h => by simp [measureReal_def, h] at hpos
  have hEm : MeasurableSet (leftWordEvent γ n) :=
    disorderSigma_le Finset.univ _ (measurableSet_leftWordEvent (by omega) (Finset.subset_univ _))
  have hEm' : MeasurableSet (resonanceEvent γ n) := by
    rw [resonanceEvent_eq γ hf]; exact measurableSet_twoWordEvent _ _ _ _ _ _
  have hcov : CoverCondition γ α c B := by
    refine coverCondition_singleEvent hγ hk.le ?_
    refine ((prob_leftWordEvent_le hγ hγ8 hr).trans (two_mul_fieldWindow_pow_le hγ hγ8 hn129 hr)).trans ?_
    have hLg : |Real.log γ| = -Real.log γ := abs_of_nonpos (Real.log_nonpos hγ.le (by linarith))
    rw [Real.rpow_def_of_pos hγ]
    refine Real.exp_le_exp.2 ?_
    have h6 : (L : ℝ) ^ α ≤ a ^ α * Real.log n ^ 2 := by
      calc (L : ℝ) ^ α ≤ (a * Real.log n ^ (2 / α)) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hLle hα0.le
        _ = _ := by rw [Real.mul_rpow ha.le hG.le, (log_le_rpow_log hα0 hα1 h5).2.2]
    have h7 : c * |Real.log γ| * (L : ℝ) ^ α ≤ |Real.log γ| * Real.log n ^ 2 := by
      calc _ ≤ c * |Real.log γ| * (a ^ α * Real.log n ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = c * |Real.log γ| * a ^ α * Real.log n ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hab.le (sq_nonneg _)
    have h8 : c * |Real.log γ| * (L : ℝ) ^ α = -(Real.log γ * (c * (L : ℝ) ^ α)) := by rw [hLg]; ring
    linarith
  obtain ⟨h6, h7⟩ := integrals_singleEvent hk hLr hEm hEm' hs h0
  exact ⟨hk, hLr, hs, hcov, h6, hpos, h7⟩

end SpinCorrelations
