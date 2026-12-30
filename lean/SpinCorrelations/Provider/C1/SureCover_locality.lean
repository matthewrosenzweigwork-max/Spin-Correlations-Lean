module

public import SpinCorrelations.Lib.Rot.SureCoverMeas
public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.sureCover_locality`. -/
theorem Provider.sureCover_locality {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c)
    {n : ℕ} (hn : 2 ≤ n) (U : Disorder n → Op n)
    (hU : ∀ ω, U ω ∈ Matrix.unitaryGroup (Config n) ℂ) :
    (∃ A : ℕ → Interval n → Disorder n → Op n, (∀ x I ω, I.len ≠ n → A x I ω = 0) ∧
      TranslateLocality γ c (sureCoverEvent (γ ^ c)) U A fun _ => 1) ∧
    ConjugationLocality γ c 1 (sureCoverEvent (γ ^ c)) U ∧
    (Measurable U → ConjugationLocalityMeasurable γ c 1 (sureCoverEvent (γ ^ c)) U) := by
  exact locality_of_univ (by omega) (coveredSites_sureCoverEvent _ hn) U hU

end SpinCorrelations

end
