module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.mem_neutralWordSpace`. -/
theorem Provider.mem_neutralWordSpace {n : ℕ} {e : WordPlace n → Bool} {ψ : Config n → ℂ} :
    ψ ∈ neutralWordSpace n e ↔ totalZ n *ᵥ ψ = 0 ∧
      ∀ p : WordPlace n, wordProjAt n p.1.1 p.1.2 p.2.2 *ᵥ ψ = (if e p then (1 : ℂ) else 0) • ψ := by
  simp [neutralWordSpace, Submodule.mem_iInf]

end SpinCorrelations

end
