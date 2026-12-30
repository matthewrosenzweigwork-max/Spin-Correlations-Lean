module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.MainSpacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_finer_spacing`. -/
theorem Provider.mainW_finer_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 129 ≤ n) {s : ℝ} (hs : (n : ℝ) ≤ s)
    (hfit : 4 * ⌈Real.logb 2 s⌉₊ + 10 ≤ n) :
    Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
        (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-s)} ∧
      (Even n →
        Real.exp (-(15 * (1 + |Real.log γ|) * Real.log s ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-s)}) := by
  have hs' : (129 : ℝ) ≤ s := le_trans (by exact_mod_cast hn) hs
  have hfit' : 0 + wordLen ⌈Real.logb 2 s⌉₊ ≤ n := by unfold wordLen; omega
  have e : (0 + 1) * s = s := by ring
  constructor
  · have key := (mainW_spacing_aux lam hγ hγ8 le_rfl hs' hs rfl hfit' fun _ => true).1
    rwa [add_zero, e] at key
  · intro heven
    obtain ⟨ρ₀, h⟩ := exists_restMag_eq_zero hfit' heven
    have key := (mainW_spacing_aux lam hγ hγ8 le_rfl hs' hs rfl hfit' ρ₀).2
    rw [h, add_zero, e] at key
    exact key.trans (measureReal_mono fun ω hω => HasCloseLevels.gap_lt hω)

end SpinCorrelations

end

