module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C3.FastW_no_stretched_spacing

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- For the fast family no stretched exponential upper bound holds for the probability of a small spacing
(lines 1765-1766), for any `λ ∈ [0,1]`; in particular the displayed bound (1.2) fails, and with it full
limited level attraction. Nothing is claimed about weaker forms of (1.2). -/
theorem fastW_no_stretched_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (∀ a : ℝ, 0 < a → ¬ ∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ≤
        C' * Real.exp (-(c' * (n : ℝ) ^ α))) ∧
    (¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν) ∧
    ¬ LLA (fastW lam) γ :=
  by exact SpinCorrelations.Provider.fastW_no_stretched_spacing h0 h1 hγ hγ8

end SpinCorrelations

end
