module

public import SpinCorrelations.Lib.Prob.ConeMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The volume of a sublevel set of `∏ x_i^{b_{i+1} - b_i}` in the cone -/

@[expose] public section

namespace SpinCorrelations

open Finset MeasureTheory

/-- Tonelli for a product of functions of one variable. -/
theorem lintegral_pi_prod {M : ℕ} (μ : Fin M → Measure ℝ) [∀ i, SigmaFinite (μ i)] {f : Fin M → ℝ → ENNReal}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ r, f i r ∂μ i := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← h.lintegral_comp (by fun_prop)]
    have e : ∀ p : ℝ × (Fin M → ℝ), ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i) =
        f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [e]
    have hg : Measurable fun x : Fin M → ℝ => ∏ i : Fin M, f i.succ (x i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin M → ℝ => ∏ i : Fin M, f i.succ (x i)) (hf 0).aemeasurable
      hg.aemeasurable, Fin.prod_univ_succ]
    congr 1
    exact ih (fun i => μ (Fin.succAbove 0 i)) fun i => hf i.succ

/-- `∫_0^1 r^s dr = 1/(s+1)` for `s > -1`. -/
theorem lintegral_rpow_Ioo {s Y : ℝ} (hs : -1 < s) (hY : 0 ≤ Y) :
    ∫⁻ r in Set.Ioo 0 Y, ENNReal.ofReal (r ^ s) = ENNReal.ofReal (Y ^ (s + 1) / (s + 1)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ s) (Set.Ioc 0 Y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).1 (intervalIntegral.intervalIntegrable_rpow' hs)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => Real.rpow_nonneg hr.1.le _)),
    ← intervalIntegral.integral_of_le hY, integral_rpow (Or.inl hs), Real.zero_rpow (by linarith), sub_zero]

/-- First part, lines 914-917: `i 2^{-i}` is nonincreasing, and strictly decreasing from `i = 2` on; so
`m 2^{i-m} < i` for `1 ≤ i < m`, `m ≥ 3`. -/
theorem mul_two_pow_lt {m i : ℕ} (hm : 3 ≤ m) (hi : 1 ≤ i) (him : i < m) : m * 2 ^ i < i * 2 ^ m := by
  -- one step
  have step : ∀ k, 1 ≤ k → (k + 1) * 2 ^ k ≤ k * 2 ^ (k + 1) := fun k hk => by
    rw [pow_succ]; nlinarith [Nat.two_pow_pos k]
  have step' : ∀ k, 2 ≤ k → (k + 1) * 2 ^ k < k * 2 ^ (k + 1) := fun k hk => by
    rw [pow_succ]; nlinarith [Nat.two_pow_pos k]
  have mono : ∀ k, i ≤ k → k * 2 ^ i ≤ i * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have h1 := step k (hi.trans hk)
      have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
      have h3 : (k + 1) * 2 ^ k * 2 ^ i ≤ k * 2 ^ (k + 1) * 2 ^ i := Nat.mul_le_mul_right _ h1
      have h4 : k * 2 ^ i * 2 ^ (k + 1) ≤ i * 2 ^ k * 2 ^ (k + 1) := Nat.mul_le_mul_right _ ih
      refine Nat.le_of_mul_le_mul_right (c := 2 ^ k) ?_ h2
      calc (k + 1) * 2 ^ i * 2 ^ k = (k + 1) * 2 ^ k * 2 ^ i := by ring
        _ ≤ k * 2 ^ (k + 1) * 2 ^ i := h3
        _ = k * 2 ^ i * 2 ^ (k + 1) := by ring
        _ ≤ i * 2 ^ k * 2 ^ (k + 1) := h4
        _ = i * 2 ^ (k + 1) * 2 ^ k := by ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := step' k (by omega)
  have h2 := mono k (by omega)
  have h3 : 0 < 2 ^ k := Nat.two_pow_pos k
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k) ?_
  calc (k + 1) * 2 ^ i * 2 ^ k = (k + 1) * 2 ^ k * 2 ^ i := by ring
    _ < k * 2 ^ (k + 1) * 2 ^ i := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos i)
    _ = k * 2 ^ i * 2 ^ (k + 1) := by ring
    _ ≤ i * 2 ^ k * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h2
    _ = i * 2 ^ (k + 1) * 2 ^ k := by ring

/-- The part of the cone where `∏ z_l^{2^l} < β`, in the variables `z = (r, y)`. -/
def sublevelZ (M : ℕ) (β : ℝ) : Set (Fin (M + 1) → ℝ) := boxZ M ∩ {z | ∏ l, z l ^ 2 ^ (l : ℕ) < β}

theorem measurableSet_sublevelZ (M : ℕ) (β : ℝ) : MeasurableSet (sublevelZ M β) := by
  refine MeasurableSet.inter ?_ (measurableSet_lt (by fun_prop) measurable_const)
  unfold boxZ
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  rw [Set.ofPred_and]
  refine (measurableSet_lt measurable_const (measurable_pi_apply l)).inter ?_
  by_cases h : l = Fin.last M
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact measurableSet_lt (measurable_pi_apply l) measurable_const

/-- The range of `y` (lines 892-895): for `0 < r_l < 1`, `0 < y`: `y^D ∏ r_l^{b_l} < β` iff `y < β^{1/D} ∏ r_l^{-b_l/D}`. -/
theorem y_range {M : ℕ} {β : ℝ} (hβ : 0 < β) {r : Fin M → ℝ} (hr : ∀ l, 0 < r l) {y : ℝ} (hy : 0 < y) :
    (∏ l, r l ^ 2 ^ (l : ℕ)) * y ^ 2 ^ M < β ↔
      y < β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M)) := by
  have hD : (0 : ℝ) < 2 ^ M := by positivity
  have hP : 0 < ∏ l, r l ^ 2 ^ (l : ℕ) := prod_pos fun l _ => pow_pos (hr l) _
  have e : β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M)) =
      (β / ∏ l, r l ^ 2 ^ (l : ℕ)) ^ ((1 : ℝ) / 2 ^ M) := by
    rw [Real.div_rpow hβ.le hP.le, ← Real.finsetProd_rpow _ _ fun l _ => (pow_pos (hr l) _).le, div_eq_mul_inv (β ^ ((1 : ℝ) / 2 ^ M)),
      ← prod_inv_distrib]
    congr 1
    refine prod_congr rfl fun l _ => ?_
    rw [← Real.rpow_natCast (r l), ← Real.rpow_mul (hr l).le, Real.rpow_neg (hr l).le]
    congr 2; push_cast; ring
  rw [e, ← Real.rpow_lt_rpow_iff (z := (2 : ℝ) ^ M) hy.le (by positivity) hD, ← Real.rpow_mul (by positivity),
    one_div, inv_mul_cancel₀ hD.ne', Real.rpow_one, lt_div_iff₀ hP, mul_comm]
  rw [show ((2 : ℝ) ^ M) = ((2 ^ M : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

/-- Lines 902-913, with `m = M + 1`, `D = 2^M` and `i = l + 1`: integration of the Jacobian over
`{F < β}`, first in `y`. The volume is `(β^{m/D}/m) ∏_{i=1}^{m-1} ∫_0^1 r^{i-1-m2^{i-m}} dr`, as an identity in `[0,∞]`. -/
theorem lintegral_sublevelZ (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫⁻ z in sublevelZ M β, ENNReal.ofReal (∏ l, z l ^ (l : ℕ)) =
      ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) *
        ∏ l : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) (Fin.last M)).symm
  have hsnoc : ∀ (y : ℝ) (r : Fin M → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) (Fin.last M)).symm
      (y, r) = Fin.snoc r y := fun y r => by
    have := Fin.insertNth_last (α := fun _ => ℝ) y r
    exact this.trans rfl
  set G : (Fin (M + 1) → ℝ) → ENNReal :=
    (sublevelZ M β).indicator fun z => ENNReal.ofReal (∏ l, z l ^ (l : ℕ)) with hG
  have hGm : Measurable G := (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_sublevelZ M β)
  rw [← lintegral_indicator (measurableSet_sublevelZ M β), ← hmp.lintegral_comp hGm]
  refine (lintegral_prod_symm' _ (hGm.comp hmp.measurable)).trans ?_
  set c := ENNReal.ofReal (β ^ ((M + 1 : ℝ) / 2 ^ M) / (M + 1)) with hc
  set f : Fin M → ℝ → ENNReal := fun l => (Set.Ioo (0 : ℝ) 1).indicator fun r =>
    ENNReal.ofReal (r ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) with hf
  have hfm : ∀ l, Measurable (f l) := fun l =>
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
  have key : ∀ r : Fin M → ℝ, ∫⁻ y, G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) (Fin.last M)).symm
      (y, r)) = c * ∏ l, f l (r l) := by
    intro r
    by_cases hr : ∀ l, r l ∈ Set.Ioo (0 : ℝ) 1
    · have hr0 : ∀ l, 0 < r l := fun l => (hr l).1
      set Y := β ^ ((1 : ℝ) / 2 ^ M) * ∏ l, r l ^ (-((2 : ℝ) ^ (l : ℕ) / 2 ^ M)) with hY
      have hY0 : 0 < Y := mul_pos (Real.rpow_pos_of_pos hβ _) (prod_pos fun l _ => Real.rpow_pos_of_pos (hr0 l) _)
      have e1 : ∀ y, G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) (Fin.last M)).symm (y, r)) =
          (Set.Ioo 0 Y).indicator (fun y => ENNReal.ofReal (∏ l, r l ^ (l : ℕ)) * ENNReal.ofReal (y ^ (M : ℝ))) y := by
        intro y
        rw [hsnoc, hG]
        have hmem : (Fin.snoc r y : Fin (M + 1) → ℝ) ∈ sublevelZ M β ↔ y ∈ Set.Ioo 0 Y := by
          have h1 : (Fin.snoc r y : Fin (M + 1) → ℝ) ∈ boxZ M ↔ 0 < y := by
            constructor
            · intro h; simpa using (h (Fin.last M)).1
            · intro h l
              induction l using Fin.lastCases with
              | last => exact ⟨by simpa using h, fun h' => absurd rfl h'⟩
              | cast l => simpa using ⟨(hr l).1, (hr l).2⟩
          have h2 : ∏ l, (Fin.snoc r y : Fin (M + 1) → ℝ) l ^ 2 ^ (l : ℕ) = (∏ l, r l ^ 2 ^ (l : ℕ)) * y ^ 2 ^ M := by
            rw [Fin.prod_univ_castSucc]; simp
          rw [sublevelZ, Set.mem_inter_iff, h1, Set.mem_ofPred_eq, h2, Set.mem_Ioo]
          exact and_congr_right fun hy => y_range hβ hr0 hy
        by_cases hy : y ∈ Set.Ioo 0 Y
        · rw [Set.indicator_of_mem (hmem.2 hy), Set.indicator_of_mem hy, Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
          rw [ENNReal.ofReal_mul (prod_nonneg fun l _ => pow_nonneg (hr0 l).le _), Real.rpow_natCast]
        · rw [Set.indicator_of_notMem (fun h => hy (hmem.1 h)), Set.indicator_of_notMem hy]
      simp_rw [e1]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop),
        lintegral_rpow_Ioo (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
                               linarith) hY0.le, hc]
      have e2 : ∀ l, f l (r l) = ENNReal.ofReal (r l ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M)) := fun l => by
        rw [hf]; exact Set.indicator_of_mem (hr l) _
      simp_rw [e2]
      rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le,
        ← ENNReal.ofReal_mul (prod_nonneg fun l _ => pow_nonneg (hr0 l).le _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e3 : Y ^ ((M : ℝ) + 1) = β ^ ((M + 1 : ℝ) / 2 ^ M) *
          ∏ l, r l ^ (-((M + 1) * 2 ^ (l : ℕ) / 2 ^ M : ℝ)) := by
        rw [hY, Real.mul_rpow (Real.rpow_pos_of_pos hβ _).le
          (prod_nonneg fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le), ← Real.rpow_mul hβ.le,
          ← Real.finsetProd_rpow _ _ fun l _ => (Real.rpow_pos_of_pos (hr0 l) _).le]
        congr 1
        · congr 1; ring
        · refine prod_congr rfl fun l _ => ?_
          rw [← Real.rpow_mul (hr0 l).le]; congr 1; ring
      have e4 : ∏ l, r l ^ ((l : ℝ) - (M + 1) * 2 ^ (l : ℕ) / 2 ^ M) =
          (∏ l, r l ^ (l : ℕ)) * ∏ l, r l ^ (-((M + 1) * 2 ^ (l : ℕ) / 2 ^ M : ℝ)) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun l _ => ?_
        rw [sub_eq_add_neg, Real.rpow_add (hr0 l), Real.rpow_natCast]
      rw [e3, e4]; ring
    · push Not at hr
      obtain ⟨l₀, hl₀⟩ := hr
      rw [prod_eq_zero (mem_univ l₀) (Set.indicator_of_notMem hl₀ _), mul_zero]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      rw [hsnoc, hG]
      refine Set.indicator_of_notMem (fun h => hl₀ ?_) _
      have := h.1 l₀.castSucc
      simp only [Fin.snoc_castSucc] at this
      exact ⟨this.1, this.2 (Fin.castSucc_lt_last l₀).ne⟩
  simp_rw [Function.comp_apply, key]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  refine (lintegral_pi_prod (fun _ => volume) hfm).trans (prod_congr rfl fun l _ => ?_)
  rw [hf]; exact lintegral_indicator measurableSet_Ioo _

end SpinCorrelations

end
