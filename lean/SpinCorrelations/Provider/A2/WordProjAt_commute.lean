module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Commute
public import SpinCorrelations.Lib.Chain.Magnet

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- Proof of `SpinCorrelations.wordProjAt_commute`. -/
theorem Provider.wordProjAt_commute {n m a : ℕ} (hm : 8 ≤ m) (h : a + wordLen m ≤ n) :
    (∀ (lam γ : ℝ) (ω : Disorder n), Commute (wordProjAt n m a h) (hamiltonian (mainW lam) γ ω)) ∧
      Commute (wordProjAt n m a h) (totalZ n) ∧
      ∀ (m' a' : ℕ) (h' : a' + wordLen m' ≤ n),
        Commute (wordProjAt n m a h) (wordProjAt n m' a' h') := by
  refine ⟨fun lam γ ω => ?_, ?_, fun m' a' h' => commute_wordProjAt_wordAt 1⟩
  · rw [mainW_eq]
    exact commute_wordProjAt_hamiltonian (mainFamily lam) γ ω
  · rw [totalZ_eq_diagonal]
    exact wordProjAt_eq_diagonal.2 _

end SpinCorrelations

end

