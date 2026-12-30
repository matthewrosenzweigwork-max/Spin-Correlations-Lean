module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.WordSpaces

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.neutralWordSpace_decomposition`. -/
theorem Provider.neutralWordSpace_decomposition (n : ℕ) :
    iSupIndep (neutralWordSpace n) ∧
      ⨆ e, neutralWordSpace n e = LinearMap.ker (toLin' (totalZ n)) ∧
      (∀ (lam γ : ℝ) (ω : Disorder n) (e : WordPlace n → Bool), ∀ ψ ∈ neutralWordSpace n e,
        hamiltonian (mainW lam) γ ω *ᵥ ψ ∈ neutralWordSpace n e) ∧
      (Even n → ∀ (p : WordPlace n) (b : Bool), ∃ e, e p = b ∧ neutralWordSpace n e ≠ ⊥) := by
  obtain ⟨h1, h2⟩ := neutralWordSpace_indep_sup n
  refine ⟨h1, h2, fun lam γ ω e ψ hψ => ?_, fun hn p b => neutralWordSpace_nontrivial hn p b⟩
  rw [mainW_eq]
  exact (mainFamily lam).hamiltonian_mem_neutralWordSpace γ ω e hψ

end SpinCorrelations

end

