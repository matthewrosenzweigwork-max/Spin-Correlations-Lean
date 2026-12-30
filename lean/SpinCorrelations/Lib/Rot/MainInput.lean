module

public import SpinCorrelations.Lib.Rot.MainEvent
public import SpinCorrelations.Lib.Rot.Obstruction
public import SpinCorrelations.Definitions

/-! The events `E_n` of the main family as an `ObstructionInput`, and the sizes of the error terms (lines 1496-1519, 1578-1632). -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix.Norms.L2Operator

theorem clog_le_three_mul_log {n : ℕ} (hn : 1 ≤ Real.log n) : (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have h1 : 1 < n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hn
  have h2 : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ n := by
    have := Nat.pow_pred_clog_lt_self 2 h1
    rw [Nat.pred_eq_sub_one] at this
    exact_mod_cast this.le
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two h1
  rw [Nat.cast_sub h4, Nat.cast_one] at h3
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ Nat.clog 2 n - 1 := by
    have : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast h4
    linarith
  nlinarith

theorem abs_log_pos {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) : 0 < |Real.log γ| := abs_pos.2 (Real.log_neg hγ hγ1).ne

/-- The constant `b` of (4.24). -/
noncomputable def rareConst (γ : ℝ) : ℝ := 27 * (1 + |Real.log γ|)

theorem rareConst_pos (γ : ℝ) : 0 < rareConst γ := by unfold rareConst; positivity

theorem log_le_rpow_log {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x) :
    x ≤ x ^ (2 / α) ∧ x ^ 2 ≤ x ^ (2 / α) ∧ (x ^ (2 / α)) ^ α = x ^ 2 := by
  have h1 : 2 ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
  refine ⟨?_, ?_, ?_⟩
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx h1
  · rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hα0.ne', Real.rpow_two]

/-- The number `h = ⌈A (log n)^{2/α}⌉` of deleted sites, line 1578. -/
noncomputable def deletedSites (α a : ℝ) (n : ℕ) : ℕ := ⌈a * Real.log n ^ (2 / α)⌉₊

/-- Lines 1592-1596: if `c|log γ| A^α ≥ b + 3` and `log n ≥ 1`, then `c|log γ| h^α ≥ (b + 3)(log n)²`. -/
theorem le_deletedSites_rpow {c L α a b : ℝ} (hcL : 0 ≤ c * L) (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    (hab : b + 3 ≤ c * L * a ^ α) {n : ℕ} (hn : 1 ≤ Real.log n) :
    (b + 3) * Real.log n ^ 2 ≤ c * L * (deletedSites α a n : ℝ) ^ α := by
  have h1 := (log_le_rpow_log hα0 hα1 hn).2.2
  have h2 : 0 ≤ Real.log n ^ (2 / α) := by positivity
  calc _ ≤ c * L * a ^ α * Real.log n ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ = c * L * (a * Real.log n ^ (2 / α)) ^ α := by rw [Real.mul_rpow ha.le h2, h1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hα0.le) hcL

/-- The sites outside `Q_n` number `O((log n)^{2/α})`, lines 1605-1607, and `(log n)² = O((log n)^{2/α})`, line 1632. -/
theorem error_terms_le {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hb : 0 ≤ b) {n : ℕ}
    (hn : 1 ≤ Real.log n) (hr : 256 ≤ obstructionDist n) :
    ((obstructionWordLen n + (n - obstructionDist n) + 2 * deletedSites α a n : ℕ) : ℝ) + 1 ≤
        (47 + 2 * a + b) * Real.log n ^ (2 / α) ∧
      b * Real.log n ^ 2 ≤ (47 + 2 * a + b) * Real.log n ^ (2 / α) := by
  obtain ⟨h1, h2, _⟩ := log_le_rpow_log hα0 hα1 hn
  set G := Real.log n ^ (2 / α)
  have h3 := clog_le_three_mul_log hn
  have h4 : obstructionWordLen n + (n - obstructionDist n) ≤ 8 * Nat.clog 2 n + 20 := by
    have h5 : Nat.log 2 (obstructionDist n) ≤ Nat.clog 2 n :=
      (Nat.log_mono_right (by unfold obstructionDist; omega)).trans (Nat.log_le_clog 2 n)
    unfold obstructionWordLen wordLen
    unfold obstructionDist at *
    omega
  have h5 : ((obstructionWordLen n + (n - obstructionDist n) : ℕ) : ℝ) ≤ 8 * Nat.clog 2 n + 20 := by exact_mod_cast h4
  have h6 : (deletedSites α a n : ℝ) < a * G + 1 := Nat.ceil_lt_add_one (by positivity)
  have h7 : 0 ≤ b * G := by positivity
  have h8 : 0 ≤ a * G := by positivity
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h2 hb]

/-- The event `E_n`: (4.6) and both field restrictions; empty if the words do not fit. -/
noncomputable def mainEvent (γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  if h : 0 + (obstructionWordLen n + obstructionDist n) ≤ n then
    twoWordEvent γ (Nat.log 2 (obstructionDist n)) 0 (obstructionDist n) h (fieldWindow γ (Nat.log 2 (obstructionDist n)))
  else ∅

theorem fieldWindow_mem {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < fieldWindow γ m ∧ fieldWindow γ m ≤ 1 / 4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : γ ^ 8 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have h2 : γ ^ wordLen m ≤ 1 := pow_le_one₀ hγ.le hγ1
  refine ⟨by unfold fieldWindow; positivity, ?_⟩
  unfold fieldWindow
  rw [div_le_iff₀ (by positivity)]
  have h3 : (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen m ≤ 1 * 1 * 1 := by
    gcongr
    norm_num
  linarith

/-- The events of the main family satisfy what the obstruction argument uses, lines 1494-1506 and 1508-1519, with
`f n = b (log n)²`. The two premises are the lower bound for `2^{-6} (qT/(4m))^{2m}` (lines 1464-1480) and the eigenvector with a large covariance
on the event (lines 1445-1455); both are proved for `mainW λ` with `λ > 0`. -/
theorem exists_mainInput {lam γ : ℝ} (h0 : 0 < lam) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hP : ∀ r : ℕ, 256 ≤ r → Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2)) ≤
      (2 : ℝ)⁻¹ ^ 6 * fieldWindow γ (Nat.log 2 r) ^ (2 * Nat.log 2 r))
    (hC : ∀ (n r : ℕ), 256 ≤ r → (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam → ∀ (h : 0 + (wordLen (Nat.log 2 r) + r) ≤ n)
      (hx : 9 + 2 ≤ n) (hx' : r + 9 + 2 ≤ n), ∀ᵐ ω ∂disorderMeasure n,
        ω ∈ twoWordEvent γ (Nat.log 2 r) 0 r h (fieldWindow γ (Nat.log 2 r)) →
          ∃ v : Config n → ℂ, braket v v = 1 ∧ (∃ E : ℝ, hamiltonian (mainW lam) γ ω *ᵥ v = (E : ℂ) • v) ∧
            1 / 2 ≤ ‖cov v (opJAt n 9 hx) (opJAt n (r + 9) hx')‖) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ (∀ n, n₁ ≤ n → 256 ≤ obstructionDist n ∧ 1 ≤ Real.log n) ∧
      ObstructionInput (mainW lam) γ (fun n => rareConst γ * Real.log n ^ 2) obstructionWordLen obstructionDist
        (mainEvent γ) n₁ := by
  obtain ⟨hfit, n₁, hn₁⟩ := exists_obstruction_threshold h0
  have h2 (n : ℕ) (hn : max n₁ 3 ≤ n) : 0 + (obstructionWordLen n + obstructionDist n) ≤ n := by
    have := hfit n (by have := (hn₁ n (le_of_max_le_left hn)).1; omega)
    omega
  have hE (n : ℕ) (hn : max n₁ 3 ≤ n) : mainEvent γ n = twoWordEvent γ (Nat.log 2 (obstructionDist n)) 0
      (obstructionDist n) (h2 n hn) (fieldWindow γ (Nat.log 2 (obstructionDist n))) := by
    unfold mainEvent
    exact dite_eq_left (h2 n hn)
  have hk (n : ℕ) : 11 ≤ obstructionWordLen n ∨ obstructionDist n < 2 := by
    by_cases h : obstructionDist n < 2
    · exact Or.inr h
    · left
      have := Nat.log_pos one_lt_two (not_lt.1 h)
      unfold obstructionWordLen wordLen; omega
  have hlog (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  refine ⟨max n₁ 3, le_max_right _ _, fun n hn => ⟨(hn₁ n (le_of_max_le_left hn)).1, hlog n (le_of_max_le_right hn)⟩, ?_⟩
  constructor
  · intro n hn
    have := (hn₁ n (le_of_max_le_left hn)).1
    rcases hk n with h | h <;> omega
  · intro n hn
    have h3 := (hn₁ n (le_of_max_le_left hn)).1
    have h4 := h2 n hn
    rcases hk n with h | h <;> omega
  · intro n hn
    have h3 := (hn₁ n (le_of_max_le_left hn)).1
    have h4 := (obstruction_positions h3).1
    rw [hE n hn]
    have h5 := (measurableSet_twoWordEvent_outside γ (h2 n hn) (fieldWindow γ (Nat.log 2 (obstructionDist n))) h4.le).2
    have e : midSites n (0 + wordLen (Nat.log 2 (obstructionDist n))) (0 + obstructionDist n) 0 =
        midSites n (obstructionWordLen n) (obstructionDist n) 0 := by rw [Nat.zero_add, Nat.zero_add]; rfl
    rw [e] at h5
    exact h5
  · intro n hn
    have h3 := (hn₁ n (le_of_max_le_left hn)).1
    have h4 := (obstruction_positions h3).1
    have h5 := fieldWindow_mem hγ (by linarith) (m := Nat.log 2 (obstructionDist n)) (by have := eight_le_log h3; omega)
    rw [hE n hn]
    refine le_trans ?_ ((hP _ h3).trans (prob_twoWordEvent hγ.le hγ8 h4.le (h2 n hn) h5.1.le h5.2).1)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h6 : Real.log (obstructionDist n) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < obstructionDist n))
        (by exact_mod_cast (by unfold obstructionDist; omega : obstructionDist n ≤ n))
    have h7 : 0 ≤ Real.log (obstructionDist n) := Real.log_natCast_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 2) (rareConst_pos γ).le
  · intro n hn hx hx'
    have h3 := hn₁ n (le_of_max_le_left hn)
    rw [hE n hn]
    exact hC n _ h3.1 h3.2.1 (h2 n hn) hx hx'

end SpinCorrelations
