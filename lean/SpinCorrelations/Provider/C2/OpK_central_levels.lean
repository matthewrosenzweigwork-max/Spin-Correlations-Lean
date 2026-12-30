module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Doublet

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.opK_central_levels`. -/
theorem Provider.opK_central_levels {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ∃ upper : Multiset ℝ, upper.card = 2 ^ (m - 1) - 1 ∧ (∀ E ∈ upper, sMin (matM v t) ≤ E) ∧
      (opK v t).charpoly.roots =
        (({sMin (matM v t), -sMin (matM v t)} + (upper + upper.map fun E => -E) :
          Multiset ℝ)).map Complex.ofReal := by
  exact ⟨upperLevels v t, card_upperLevels v t, fun _ h => sMin_le_of_mem_upperLevels h, roots_charpoly_opK_central hm v t⟩

end SpinCorrelations

end
