module

public import SpinCorrelations.Frozen.A2.DeltaPhi_bound

/-! The sentence of lines 335-336 on the size of the perturbation, as a consequence of (1.7). -/

@[expose] public section

namespace SpinCorrelations

open scoped Matrix.Norms.L2Operator

/-- Lines 335-336: "The perturbation can be made arbitrarily small in the weighted norm of (1.7)." For `0 < γ ≤ 1/8`, a weight `0 < b < |log γ|` and
`ε > 0` there is `λ₀ ∈ (0,1]` such that for `0 < λ ≤ λ₀`, all `n` and every realization of the disorder,
`sup_x ∑_{I ∋ x} e^{b|I|} ‖ΔΦ_I‖ ≤ ε`, with `ΔΦ_I = γ^{|I|} ξ_I (W_I(λ) - W_I(0))`. -/
theorem deltaPhi_arbitrarily_small {γ b ε : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (hb : 0 < b) (hbγ : b < |Real.log γ|) (hε : 0 < ε) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ 1 ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ (n : ℕ) (ω : Disorder n),
      ⨆ x : Fin n, ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤ ε := by
  obtain ⟨S, hS, h⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ (n : ℕ) (ω : Disorder n) (x : Fin n),
      ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤ lam * S :=
    ⟨_, tsum_nonneg fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (Real.exp_pos b).le hγ.le) _),
      fun lam h0 h1 => (deltaPhi_bound h0 h1 hγ hγ8 hb hbγ).2⟩
  have hS1 : 0 < S + 1 := by linarith
  refine ⟨min 1 (ε / (S + 1)), lt_min one_pos (div_pos hε hS1), min_le_left _ _, fun lam h0 hl n ω => ?_⟩
  refine Real.iSup_le (fun x => (h lam h0.le (hl.trans (min_le_left _ _)) n ω x).trans ?_) hε.le
  calc lam * S ≤ lam * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) h0.le
    _ ≤ ε := (le_div_iff₀ hS1).1 (hl.trans (min_le_right _ _))

end SpinCorrelations

end
