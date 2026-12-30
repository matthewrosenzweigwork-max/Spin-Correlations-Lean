module

public import SpinCorrelations.Basis.C2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.C2.OpK_central_levels

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The two central eigenvalues of `K(v,t)` are `s_min(M)` and `-s_min(M)`: with multiplicity, `D - 1` of the
other eigenvalues are at least `s_min(M)` and `D - 1` are at most `-s_min(M)`. So `2 s_min(M)` is the spacing
of the two central eigenvalues (lines 532-533, 803, 922-924). -/
theorem opK_central_levels {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ∃ upper : Multiset ℝ, upper.card = 2 ^ (m - 1) - 1 ∧ (∀ E ∈ upper, sMin (matM v t) ≤ E) ∧
      (opK v t).charpoly.roots =
        (({sMin (matM v t), -sMin (matM v t)} + (upper + upper.map fun E => -E) :
          Multiset ℝ)).map Complex.ofReal :=
  by exact SpinCorrelations.Provider.opK_central_levels hm v t

end SpinCorrelations

end
