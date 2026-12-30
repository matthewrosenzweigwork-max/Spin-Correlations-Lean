module

public import SpinCorrelations.Basis.B2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Chain.Example

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Proof of `SpinCorrelations.example_geometry`. -/
theorem Provider.example_geometry (n : ℕ) {m d : ℕ} (hd : 1 ≤ d) (hm : 8 ≤ m) (hmd : d ≤ 4 * m - 4) :
    (∀ i, (exampleY n m d i : ℕ) = exampleX n m d i + (4 * m - 3)) ∧
      (∀ i j : Fin (exampleCount n m d), (j : ℕ) = i + 1 →
        (exampleX n m d j : ℕ) = exampleY n m d i + (d + 13)) ∧
      (∀ i j, d + 1 ≤ (((exampleX n m d i : ℕ) : ℤ) - ((exampleY n m d j : ℕ) : ℤ)).natAbs) ∧
      SupportedIn (Finset.univ.image (exampleX n m d)) (exampleA n m d) ∧
      SupportedIn (Finset.univ.image (exampleY n m d)) (exampleB n m d) ∧
      ‖exampleA n m d‖ ≤ 1 ∧ ‖exampleB n m d‖ ≤ 1 := by
  obtain ⟨-, -, h1, h2, h3⟩ := example_intervals (n := n) hd hm hmd
  exact ⟨h1, h2, h3, (prod_pauliZ _).1, (prod_pauliZ _).1, (prod_pauliZ _).2, (prod_pauliZ _).2⟩

end SpinCorrelations

end

