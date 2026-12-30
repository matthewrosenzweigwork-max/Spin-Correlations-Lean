module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Mem_neutralWordSpace

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Membership in the joint eigenspace, written out. -/
theorem mem_neutralWordSpace {n : ℕ} {e : WordPlace n → Bool} {ψ : Config n → ℂ} :
    ψ ∈ neutralWordSpace n e ↔ totalZ n *ᵥ ψ = 0 ∧
      ∀ p : WordPlace n, wordProjAt n p.1.1 p.1.2 p.2.2 *ᵥ ψ = (if e p then (1 : ℂ) else 0) • ψ :=
  by exact SpinCorrelations.Provider.mem_neutralWordSpace

end SpinCorrelations

end
