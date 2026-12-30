module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.MainSpacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_small_gap_neutral`. -/
theorem Provider.mainW_small_gap_neutral {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 129 ≤ n) (heven : Even n) :
    Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
      (disorderMeasure n).real
        {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))} := by
  have hs : (129 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ρ₀, h⟩ := exists_restMag_eq_zero (main_word_fits hn) heven
  have key := (mainW_spacing_aux lam hγ hγ8 ha.le hs le_rfl rfl (main_word_fits hn) ρ₀).2
  rw [h] at key
  exact key.trans (measureReal_mono fun ω hω =>
    lt_of_lt_of_le (HasCloseLevels.gap_lt hω) (exp_level_le a n))

end SpinCorrelations

end

