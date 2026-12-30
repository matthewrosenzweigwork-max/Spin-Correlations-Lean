module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.FastW_quasilocal_diagonalization_cover

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Lines 954-958 with 1836-1838: for the fast family at `λ = 0` the random set of the diagonalization covers a given
site with probability less than `1.1·10⁻¹¹`. Proved from `fastW_quasilocal_diagonalization_sharp` and the numerical
part of `prob_mem_coveredSites_badEvent`. -/
theorem fastW_quasilocal_diagonalization_cover {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} < 1.1 * (10 : ℝ) ^ (-11 : ℤ) :=
  by exact SpinCorrelations.Provider.fastW_quasilocal_diagonalization_cover hγ hγ8 hn

end SpinCorrelations

end
