module

public import SpinCorrelations.Lib.Rot.Consequences
public import SpinCorrelations.Lib.Rot.Data
public import SpinCorrelations.Lib.Matrix.Resonance
public import SpinCorrelations.Lib.Prob.Numerics27
public import SpinCorrelations.Lib.Chain.EigenBasics

/-! The obstruction argument for `mainW λ`: the correlated eigenvector on `E_n` and the probability of `E_n`. -/

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- For every word family: almost surely, on an event of two words on which the matrix `G` has a resonant vector, `H_n` has a unit eigenvector
with `|Cov(J_x, J_{x+r})| ≥ 1/2`, for the word at the left end of the chain. -/
theorem WordFamily.ae_exists_correlated (F : WordFamily) {j n r : ℕ} {γ : ℝ} (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j)
    (hF : 0 + (wordLen (F.size j) + r) ≤ n) {w : ℝ}
    (hres : ∀ ω ∈ twoWordEvent γ (F.size j) 0 r hF w, Resonant (opG (effField γ ω (F.size j) 0 (by omega)) (F.wordT γ ω j 0 (by omega))
      (effField γ ω (F.size j) (0 + r) (by omega)) (F.wordT γ ω j (0 + r) (by omega)) (F.bridgeU γ ω j 0 r hF)))
    (hx : 9 + 2 ≤ n) (hx' : r + 9 + 2 ≤ n) :
    ∀ᵐ ω ∂disorderMeasure n, ω ∈ twoWordEvent γ (F.size j) 0 r hF w →
      ∃ v : Config n → ℂ, braket v v = 1 ∧ (∃ E : ℝ, hamiltonian F.toW γ ω *ᵥ v = (E : ℂ) • v) ∧
        1 / 2 ≤ ‖cov v (opJAt n 9 hx) (opJAt n (r + 9) hx')‖ := by
  filter_upwards [ae_hasSimpleSpectrum_aux F.toW γ n] with ω hs hω
  have hH := (F.hamiltonian_isRealSymm γ ω).isHermitian
  obtain ⟨ψ, hψ⟩ := exists_isEigenbasis_aux hH
  have h1 := (WordFamily.card_resonant hj hr hF hH hs (hres ω hω) (by omega) hx' (by omega)).1 ψ hψ
  have h2 := (F.card_freeRest_ge hj hex hr hF).2
  have h3 : 0 < Nat.card {σ // 1 / 2 ≤ ‖cov (ψ σ) (opJAt n (0 + 9) (by omega)) (opJAt n (r + 9) hx')‖} := by
    have : 0 < 2 ^ (n - 2 * wordLen (F.size j)) := by positivity
    omega
  obtain ⟨⟨σ, hσ⟩⟩ := (Nat.card_pos_iff.1 h3).1
  exact ⟨ψ σ, by simpa using hψ.orthonormal σ σ, hψ.eigenvector σ, hσ⟩

/-- Lines 1507-1519, for `mainW λ`, `0 < λ ≤ 1`: there is `n₁` such that for `n ≥ n₁` the event `E_n` has probability at least
`e^{-b (log n)²}`, `b = 27(1+|log γ|)`, and almost surely on `E_n` some unit eigenvector of `H_n` has
`|Cov(J_{x_n}, J_{x_n+r})| ≥ 1/2`; and `E_n` uses no coordinate of the disorder inside `D_n`. -/
theorem mainInput {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₁ : ℕ, 3 ≤ n₁ ∧ (∀ n, n₁ ≤ n → 256 ≤ obstructionDist n ∧ 1 ≤ Real.log n) ∧
      ObstructionInput (mainW lam) γ (fun n => rareConst γ * Real.log n ^ 2) obstructionWordLen obstructionDist
        (mainEvent γ) n₁ := by
  have hγ1 : γ ≤ 1 := by linarith
  refine exists_mainInput h0 hγ hγ8 (fun r hr => ?_) fun n r hr hlam hF hx hx' => ?_
  · refine (exp_neg_twentyseven_le (eight_le_log hr) (Nat.pow_log_le_self 2 (by omega)) hγ hγ1).trans ?_
    have hw := (fieldWindow_bounds hγ hγ1 (Nat.log 2 r)).1
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [mainW_eq]
    have hm := eight_le_log hr
    set m := Nat.log 2 r with hmdef
    have hr1 : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hr2 : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two r
    have hD : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
    have hD2 : 2 ≤ 2 ^ (m - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    have hg8 : γ ^ 8 ≤ 1 := pow_le_one₀ hγ.le hγ1
    refine (mainFamily lam).ae_exists_correlated (j := m) hm le_rfl (Finset.mem_Ico.2 ⟨hr1, hr2⟩) hF (fun ω hω => ?_) hx hx'
    refine (mainFamily lam).resonant_of_mem_twoWordEvent (j := m) hm hγ hF (q := (2 : ℝ)⁻¹ ^ 12 * γ ^ 8) (by positivity) ?_ ?_ ?_ ?_ ?_ hω
    · exact (mul_le_of_le_one_right (by positivity) hg8).trans (by norm_num)
    · exact h0
    · change γ ^ r * lam ≤ 1 / 16
      have h3 : γ ^ r ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le hγ1 (by omega)
      have h4 := pow_le_pow_left₀ hγ.le hγ8 2
      have h5 := mul_le_of_le_one_right (pow_nonneg hγ.le r) h1
      norm_num at h4; linarith
    · change 4 * 1 * ((2 : ℝ)⁻¹ ^ 12 * γ ^ 8) ^ (2 ^ (m - 1)) ≤ (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * (γ ^ r * lam)
      have := four_mul_pow_le hγ hγ1 hD2 (by omega : r < 4 * 2 ^ (m - 1)) hlam
      linarith
    · change fieldWindow γ m = (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * (γ ^ wordLen m * 1) / (4 * (m : ℝ))
      rw [mul_one]; rfl

end SpinCorrelations
