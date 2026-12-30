module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C1.SureCover_locality

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Lines 404-406: if `n ≥ 2` and `γ^c ≥ 2^{-1/2}`, then with the events `sureCoverEvent` the locality hypothesis
(1.9) holds with `C_n = 1`, using only the full interval, for every unitary `U`, in particular for every
diagonalization. For both conjugations of arbitrary observables the locality estimate also holds with constant `1`,
with measurable terms if `U` is measurable. -/
theorem sureCover_locality {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c)
    {n : ℕ} (hn : 2 ≤ n) (U : Disorder n → Op n)
    (hU : ∀ ω, U ω ∈ Matrix.unitaryGroup (Config n) ℂ) :
    (∃ A : ℕ → Interval n → Disorder n → Op n, (∀ x I ω, I.len ≠ n → A x I ω = 0) ∧
      TranslateLocality γ c (sureCoverEvent (γ ^ c)) U A fun _ => 1) ∧
    ConjugationLocality γ c 1 (sureCoverEvent (γ ^ c)) U ∧
    (Measurable U → ConjugationLocalityMeasurable γ c 1 (sureCoverEvent (γ ^ c)) U) :=
  by exact SpinCorrelations.Provider.sureCover_locality hγ hγ1 hc hu hn U hU

end SpinCorrelations

end
