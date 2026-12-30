module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.FastW_memory_persists

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Local spin memory persists for all time also for the fast family: one constant `c > 0` bounds
`2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all real `t` and all sites `x`
(lines 1838-1839, "The estimates of Section 5.1 apply unchanged"). Proved from `fastW_memory` and
`memory_bound_pos`. -/
theorem fastW_memory_persists : ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∀ (γ : ℝ) (n : ℕ) (ω : Disorder n) (t : ℝ) (x : Fin n),
      c ≤ ((2 : ℝ) ^ n)⁻¹ *
        (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).re :=
  by exact SpinCorrelations.Provider.fastW_memory_persists

end SpinCorrelations

end
