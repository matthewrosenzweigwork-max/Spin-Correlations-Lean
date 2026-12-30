module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B2.MainW_memory

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- (5.1), lines 1684-1691: for every realization of the disorder, every real `t` and every site `x`,
`2^{-n} tr(τ_t(Z_x) Z_x) ≥ 1 - 2 ∑_{m ≥ 8} k_m 2^{m - k_m}`. The trace is real and the series converges.
No bound on `γ` is needed. -/
theorem mainW_memory {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    (x : Fin n) :
    Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ))) ∧
      (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
          (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ *
          (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).re :=
  by exact SpinCorrelations.Provider.mainW_memory h0 h1 γ ω t x

end SpinCorrelations

end
