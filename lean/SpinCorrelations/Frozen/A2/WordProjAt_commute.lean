module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.WordProjAt_commute

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The projections `P_I` recording the occurrence of a word on `I` commute with `H_n`, for every `λ`, with the
total magnetization, and with each other (lines 306-309, 639-649). -/
theorem wordProjAt_commute {n m a : ℕ} (hm : 8 ≤ m) (h : a + wordLen m ≤ n) :
    (∀ (lam γ : ℝ) (ω : Disorder n), Commute (wordProjAt n m a h) (hamiltonian (mainW lam) γ ω)) ∧
      Commute (wordProjAt n m a h) (totalZ n) ∧
      ∀ (m' a' : ℕ) (h' : a' + wordLen m' ≤ n),
        Commute (wordProjAt n m a h) (wordProjAt n m' a' h') :=
  by exact SpinCorrelations.Provider.wordProjAt_commute hm h

end SpinCorrelations

end
