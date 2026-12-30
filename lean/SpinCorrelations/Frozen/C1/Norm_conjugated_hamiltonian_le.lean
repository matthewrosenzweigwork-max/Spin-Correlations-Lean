module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.Norm_conjugated_hamiltonian_le

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 406-407: the full diagonal Hamiltonian has norm at most `n/(1-γ)`, for every realization, every
`λ ∈ [0,1]` and every unitary `U`. -/
theorem norm_conjugated_hamiltonian_le {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ < 1) {n : ℕ} (ω : Disorder n) {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Config n) ℂ) :
    ‖Uᴴ * hamiltonian (mainW lam) γ ω * U‖ ≤ n / (1 - γ) :=
  by exact SpinCorrelations.Provider.norm_conjugated_hamiltonian_le h0 h1 hγ hγ1 ω hU

end SpinCorrelations

end
