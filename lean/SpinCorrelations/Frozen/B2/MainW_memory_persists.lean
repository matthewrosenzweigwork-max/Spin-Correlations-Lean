module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_memory_persists

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 81, 196, 314-315: in both examples, `λ = 0` and `λ > 0`, local spin memory persists for all time.
One constant `c > 0` bounds `2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all
real `t` and all sites `x`. Proved from `mainW_memory` and `memory_bound_pos`. -/
theorem mainW_memory_persists : ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∀ (γ : ℝ) (n : ℕ) (ω : Disorder n) (t : ℝ) (x : Fin n),
      c ≤ ((2 : ℝ) ^ n)⁻¹ *
        (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).re :=
  by exact SpinCorrelations.Provider.mainW_memory_persists

end SpinCorrelations

end
