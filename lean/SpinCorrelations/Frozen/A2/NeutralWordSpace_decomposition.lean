module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.NeutralWordSpace_decomposition

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Even within the sector of zero magnetization, the joint eigenspaces of the word projections give a
decomposition into invariant subspaces (lines 306-311): they are independent, their sum is the whole
sector, and `H_n` maps each of them into itself, for every `λ`. The last clause, not printed, says that the
decomposition is not trivial: for `n` even each projection takes both eigenvalues in the sector. -/
theorem neutralWordSpace_decomposition (n : ℕ) :
    iSupIndep (neutralWordSpace n) ∧
      ⨆ e, neutralWordSpace n e = LinearMap.ker (toLin' (totalZ n)) ∧
      (∀ (lam γ : ℝ) (ω : Disorder n) (e : WordPlace n → Bool), ∀ ψ ∈ neutralWordSpace n e,
        hamiltonian (mainW lam) γ ω *ᵥ ψ ∈ neutralWordSpace n e) ∧
      (Even n → ∀ (p : WordPlace n) (b : Bool), ∃ e, e p = b ∧ neutralWordSpace n e ≠ ⊥) :=
  by exact SpinCorrelations.Provider.neutralWordSpace_decomposition n

end SpinCorrelations

end
