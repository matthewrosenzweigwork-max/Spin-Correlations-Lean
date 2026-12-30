module

public import SpinCorrelations.Lib.Matrix.Resonance
public import SpinCorrelations.Lib.Prob.Numerics27
public import SpinCorrelations.Lib.Chain.FreeCount
public import SpinCorrelations.Lib.Chain.WellFormed

/-! # The rare event behind (1.6) and the fraction of resonant eigenstates (lines 285-287) -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Lines 285-287: the event of Section 4 with `m = ⌊log₂ r⌋`, `w = qT/(4m)`: its probability lies between `2^{-6} w^{2m}` and
`2^{-6} (2w)^{2m}`, and almost surely on it at least the fraction `2^{-21} r^{-8}` of any eigenbasis has `|Cov| ≥ 1/2` (lines 285-289). -/
theorem resonant_fraction_aux {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) (h : y + 2 ≤ n) (h' : y + r + 2 ≤ n) :
    ∃ E : Set (Disorder n), MeasurableSet E ∧
      (2 : ℝ)⁻¹ ^ 6 * fieldWindow γ (Nat.log 2 r) ^ (2 * Nat.log 2 r) ≤ (disorderMeasure n).real E ∧
      (disorderMeasure n).real E ≤ (2 : ℝ)⁻¹ ^ 6 * (2 * fieldWindow γ (Nat.log 2 r)) ^ (2 * Nat.log 2 r) ∧
      ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (mainW lam) γ ω) (ψ ω)) →
        ∀ᵐ ω ∂disorderMeasure n, ω ∈ E → ((2 : ℝ) ^ 21 * (r : ℝ) ^ 8)⁻¹ * 2 ^ n ≤
          (Nat.card {i : Config n // 1 / 2 ≤ ‖cov (ψ ω i) (opJAt n y h) (opJAt n (y + r) h')‖} : ℝ) := by
  have h0 : 0 < lam := (zpow_pos two_pos _).trans_le hlam
  have hγ1 : γ ≤ 1 := by linarith
  have hm : 8 ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two (by norm_num; exact hr)
  have hr1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hr2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self one_lt_two r
  have hD : 2 ≤ 2 ^ (Nat.log 2 r - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD4 : r < 4 * 2 ^ (Nat.log 2 r - 1) := by
    have e : 4 * 2 ^ (Nat.log 2 r - 1) = 2 ^ (Nat.log 2 r + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    rw [e]; exact hr2
  have hp := four_mul_pow_le hγ hγ1 hD hD4 hlam
  set m := Nat.log 2 r with hmd
  obtain ⟨a, rfl⟩ : ∃ a, y = a + 9 := ⟨y - 9, by omega⟩
  have hF : a + (wordLen m + r) ≤ n := by unfold wordLen; omega
  have hd : r ∈ (mainFamily lam).dist m := Finset.mem_Ico.2 ⟨hr1, hr2⟩
  have hk : wordLen m ≤ r := by
    have := three_wordLen_le_two_pow hm; omega
  obtain ⟨w0, w1⟩ := fieldWindow_bounds hγ hγ1 m
  obtain ⟨p1, p2⟩ := prob_twoWordEvent hγ.le hγ8 hk hF w0 w1
  refine ⟨twoWordEvent γ m a r hF (fieldWindow γ m), measurableSet_twoWordEvent γ m a r hF _, p1, p2, fun ψ hψ => ?_⟩
  filter_upwards [ae_hasSimpleSpectrum_aux (mainW lam) γ n] with ω hs hω
  have hγ8' : γ ^ 8 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hq : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 := by positivity
  have hq' : (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 ≤ 1 / 512 := (mul_le_of_le_one_right (by positivity) hγ8').trans (by norm_num)
  have hgr : γ ^ r * lam ≤ 1 / 16 := by
    have h3 : γ ^ r ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le hγ1 (by omega)
    have h4 := pow_le_pow_left₀ hγ.le hγ8 2
    have h5 := mul_le_of_le_one_right (pow_nonneg hγ.le r) h1
    norm_num at h4; linarith
  have hres := (mainFamily lam).resonant_of_mem_twoWordEvent (j := m) hm hγ hF hq hq' h0 hgr
    (by change 4 * 1 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) ^ (2 ^ (m - 1)) ≤ _ * (γ ^ r * lam); linarith)
    (w := fieldWindow γ m) (by
      change fieldWindow γ m = _ * (γ ^ wordLen m * 1) / (4 * (m : ℝ))
      unfold fieldWindow; rw [mul_one]) hω
  rw [mainW_eq] at hs
  have hψ' := hψ ω
  rw [mainW_eq] at hψ'
  exact WordFamily.fraction_resonant (F := mainFamily lam) (j := m) hm le_rfl hd hF hr1
    ((mainFamily lam).hamiltonian_isRealSymm γ ω).isHermitian hs hres h h' (by omega) hψ'

end SpinCorrelations

end
