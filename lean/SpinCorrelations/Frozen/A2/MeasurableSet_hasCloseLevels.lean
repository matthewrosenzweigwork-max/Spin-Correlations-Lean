module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.MeasurableSet_hasCloseLevels

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The event of `mainW_small_gap_sector` is measurable (lines 144-148, 262-264). -/
theorem measurableSet_hasCloseLevels {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (γ : ℝ) (n : ℕ)
    (δ : ℝ) :
    MeasurableSet
      {ω : Disorder n | ∃ M : ℤ, HasCloseLevels (sectorPart M (hamiltonian W γ ω)) δ} :=
  by exact SpinCorrelations.Provider.measurableSet_hasCloseLevels hW γ n δ

end SpinCorrelations

end
