module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Doublet

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.doublet`. -/
theorem Provider.doublet {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    sMin (matM v t) ≤ t * q ^ (2 ^ (m - 1)) ∧
      (∃ others : Multiset ℝ,
        (opK v t).charpoly.roots =
          (({sMin (matM v t), -sMin (matM v t)} + others : Multiset ℝ)).map Complex.ofReal ∧
        others.card = 2 * 2 ^ (m - 1) - 2 ∧
        ∀ E ∈ others, |E - t| ≤ q * t ∨ |E + t| ≤ q * t) ∧
      ∃ P, IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P ∧
        ‖P - projP0 m‖ ≤ 2 * q := by
  exact doublet_aux v (by omega) ht hq hq4 hd

end SpinCorrelations

end
