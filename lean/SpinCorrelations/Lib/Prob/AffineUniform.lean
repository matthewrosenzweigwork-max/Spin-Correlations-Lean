module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SpinCorrelations.Definitions

/-! # Affine functions of one uniform variable; small gaps of a diagonal matrix -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Set

/-- For `u` uniform on `[0,1]` and `|c| ≥ 2`, `P(|b + c u| < ε) ≤ ε`: an interval of length `2ε/|c|`. -/
theorem volume_affine_lt_le (b : ℝ) {c : ℝ} (hc : 2 ≤ |c|) {ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure unitInterval) {u | |b + c * (u : ℝ)| < ε} ≤ ENNReal.ofReal ε := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hcp : 0 < |c| := abs_pos.2 hc0
  have hsub : {x : ℝ | |b + c * x| < ε} ⊆ Metric.ball (-(b / c)) (ε / |c|) := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hcp, ← abs_mul]
    have : (x - -(b / c)) * c = b + c * x := by field_simp; ring
    rwa [this]
  have hm : MeasurableSet {x : ℝ | |b + c * x| < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h1 := unitInterval.measurePreserving_subtypeVal.measure_preimage hm.nullMeasurableSet
  calc (volume : Measure unitInterval) {u | |b + c * (u : ℝ)| < ε}
      = (volume.restrict (Icc 0 1)) {x : ℝ | |b + c * x| < ε} := h1
    _ ≤ volume (Metric.ball (-(b / c)) (ε / |c|)) :=
        (Measure.restrict_apply_le _ _).trans (measure_mono hsub)
    _ = ENNReal.ofReal (2 * (ε / |c|)) := Real.volume_ball _ _
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_div_assoc, div_le_iff₀ hcp]; nlinarith

/-- Fubini: if a function of independent uniform variables is affine in the variable `i`, with slope of modulus at
least 2 given all the others, then `P(|f| < ε) ≤ ε` (lines 170-173, 945-950). -/
theorem prob_affine_lt_le {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) {f : (κ → unitInterval) → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : 2 ≤ |c|)
    (haff : ∀ ω u, f (Function.update ω i u) = f (Function.update ω i 0) + c * u) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ => (volume : Measure unitInterval)) {ω | |f ω| < ε} ≤ ENNReal.ofReal ε := by
  have hm : MeasurableSet {ω | |f ω| < ε} :=
    measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const
  have hF : Measurable (indicator {ω | |f ω| < ε} (1 : (κ → unitInterval) → ENNReal)) :=
    measurable_one.indicator hm
  rw [← lintegral_indicator_one hm, lintegral_eq_lmarginal_univ (fun _ => 0),
    lmarginal_erase' _ hF (Finset.mem_univ i)]
  refine (lmarginal_mono (g := fun _ => ENNReal.ofReal ε) fun ω => ?_) _ |>.trans ?_
  · have hmu : MeasurableSet {u : unitInterval | |f (Function.update ω i u)| < ε} :=
      measurableSet_lt (continuous_abs.measurable.comp (hf.comp (measurable_update ω))) measurable_const
    have e : (fun u => indicator {ω | |f ω| < ε} (1 : (κ → unitInterval) → ENNReal)
        (Function.update ω i u)) = indicator {u : unitInterval | |f (Function.update ω i u)| < ε} 1 := rfl
    rw [e, lintegral_indicator_one hmu]
    have e2 : {u : unitInterval | |f (Function.update ω i u)| < ε} =
        {u : unitInterval | |f (Function.update ω i 0) + c * (u : ℝ)| < ε} := by
      ext u; rw [mem_ofPred_eq, mem_ofPred_eq, haff ω u]
    rw [e2]
    exact volume_affine_lt_le _ hc hε
  · rw [lmarginal, lintegral_const, measure_univ, mul_one]

/-- Two entries of a list among which `{a, b}` is a sub-multiset have different indices. -/
theorem exists_ne_of_pair_le_map {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ι → α} {a b : α}
    (h : ({a, b} : Multiset α) ≤ Finset.univ.val.map d) : ∃ i j, i ≠ j ∧ a = d i ∧ b = d j := by
  have ha : a ∈ Finset.univ.val.map d := Multiset.mem_of_le h (by simp)
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
  rw [← Multiset.cons_erase hi, Multiset.map_cons, Multiset.insert_eq_cons, Multiset.cons_le_cons_iff,
    Multiset.singleton_le] at h
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨i, j, fun e => (Finset.univ.nodup.mem_erase_iff.1 hj).1 e.symm, rfl, rfl⟩

theorem roots_charpoly_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d),
    Multiset.map_map]
  rfl

/-- A small gap of a diagonal matrix with at least two entries means two close entries. -/
theorem exists_close_of_gap_diagonal_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {d : ι → ℂ}
    {ε : ℝ} (h : gap (Matrix.diagonal d) < ε) : ∃ i j, i ≠ j ∧ ‖d i - d j‖ < ε := by
  have hr := roots_charpoly_diagonal d
  rw [gap, hr] at h
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne ι
  have hne : {r : ℝ | ∃ a b : ℂ, ({a, b} : Multiset ℂ) ≤ Finset.univ.val.map d ∧ r = ‖a - b‖}.Nonempty := by
    refine ⟨_, d i₀, d j₀, ?_, rfl⟩
    have : ({i₀, j₀} : Finset ι).val ≤ Finset.univ.val := Finset.val_le_iff.2 (Finset.subset_univ _)
    have := Multiset.map_le_map (f := d) this
    rwa [Finset.insert_val_of_notMem (by simpa using hij)] at this
  obtain ⟨_, ⟨a, b, hab, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  obtain ⟨i, j, hne', rfl, rfl⟩ := exists_ne_of_pair_le_map hab
  exact ⟨i, j, hne', hlt⟩

/-- Conversely two close entries give a small gap. -/
theorem gap_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) {i j : ι} (hij : i ≠ j) :
    gap (Matrix.diagonal d) ≤ ‖d i - d j‖ := by
  have hr := roots_charpoly_diagonal d
  refine csInf_le ⟨0, ?_⟩ ⟨d i, d j, ?_, rfl⟩
  · rintro _ ⟨a, b, _, rfl⟩; exact norm_nonneg _
  · have : ({i, j} : Finset ι).val ≤ Finset.univ.val := Finset.val_le_iff.2 (Finset.subset_univ _)
    have := Multiset.map_le_map (f := d) this
    rwa [Finset.insert_val_of_notMem (by simpa using hij), ← hr] at this

end SpinCorrelations

end
