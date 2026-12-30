module

public import SpinCorrelations.Basis.C3
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.FastNumerics

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.fastW_decay`. -/
theorem Provider.fastW_decay :
    (∀ ℓ : ℕ, BddAbove (Set.range fun lam : unitInterval => ‖fastW lam ℓ‖)) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun ℓ : ℕ => Real.exp ((ℓ : ℝ) ^ p) * ⨆ lam : unitInterval, ‖fastW lam ℓ‖)
          atTop (𝓝 0) := by
  exact ⟨fastW_decay_aux.1, fun p _ => fastW_decay_aux.2 p⟩

end SpinCorrelations

end

