module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MainW_lla_fails_at_scale

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- **Limited level attraction fails at every exponential scale** `ε = e^{-an}`, also in the sector of zero
magnetization (lines 67-69, 257-262). For given `a > 0`, `C₀` and `ν` with `aν > log C₀` the bound (1.2) at
this `ε`, whose right-hand side is then exponentially small, is violated for all large `n`; for `n` even also
by the minimum spacing in the neutral sector. (If `aν ≤ log C₀` the bound at this `ε` is at least one, so it holds
trivially.) `n₀` does not depend on `λ`. Proved from `mainW_small_gap` and `mainW_small_gap_neutral`. -/
theorem mainW_lla_fails_at_scale {C₀ ν a γ : ℝ} (hC : 0 < C₀) (ha0 : 0 < a)
    (ha : Real.log C₀ < a * ν) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real {ω | gap (hamiltonian (mainW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → C₀ ^ n * Real.exp (-(a * n)) ^ ν <
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (mainW lam) γ ω)) < Real.exp (-(a * n))}) :=
  by exact SpinCorrelations.Provider.mainW_lla_fails_at_scale hC ha0 ha hγ hγ8

end SpinCorrelations

end
