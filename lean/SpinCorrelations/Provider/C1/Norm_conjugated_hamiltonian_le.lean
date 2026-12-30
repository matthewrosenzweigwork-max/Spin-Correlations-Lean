module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.NormHamiltonian

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.norm_conjugated_hamiltonian_le`. -/
theorem Provider.norm_conjugated_hamiltonian_le {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ < 1) {n : ℕ} (ω : Disorder n) {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Config n) ℂ) :
    ‖Uᴴ * hamiltonian (mainW lam) γ ω * U‖ ≤ n / (1 - γ) := by
  obtain ⟨e, h2, h3⟩ := norm_conj_hamiltonian_le (W := mainW lam)
    (fun ℓ => by rw [mainW_eq]; exact (mainFamily lam).norm_toW_le (mainFamily_bridgeLeOne h0 h1) ℓ) hγ hγ1 ω hU
  rw [e]; exact h2.trans h3

end SpinCorrelations

end
