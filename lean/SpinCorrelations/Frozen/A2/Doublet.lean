module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.A2.Doublet

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- **Doublet lemma**, Lemma 2.1, lines 521-529. Let `D = 2^{m-1}`, `|d_j| ≤ qt` for `1 ≤ j ≤ D`,
`0 < q < 1/4`. Counted with multiplicity, the eigenvalues of `K(v,t)` are `σ`, `-σ` with
`σ = s_min(M) ≤ t q^D`, and `2D - 2` others, each within `qt` of `t` or `-t`. The spectral projection `P` of
the central pair satisfies `‖P - P_0‖ ≤ 2q`. -/
theorem doublet {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    sMin (matM v t) ≤ t * q ^ (2 ^ (m - 1)) ∧
      (∃ others : Multiset ℝ,
        (opK v t).charpoly.roots =
          (({sMin (matM v t), -sMin (matM v t)} + others : Multiset ℝ)).map Complex.ofReal ∧
        others.card = 2 * 2 ^ (m - 1) - 2 ∧
        ∀ E ∈ others, |E - t| ≤ q * t ∨ |E + t| ≤ q * t) ∧
      ∃ P, IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P ∧
        ‖P - projP0 m‖ ≤ 2 * q :=
  by exact SpinCorrelations.Provider.doublet hm v ht hq hq4 hd

end SpinCorrelations

end
