module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Provider.B1.FastW_quasilocal_diagonalization_sharp

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Lines 1836-1838 ("All upper bounds in Section 3 persist"), for the part of Section 3 up to line 1120: for the
fast family at `λ = 0` one random set `𝓡 = coveredSites B` and one `U` satisfy the conclusions of DHH Theorem 1 with
the same constants, the bounds of lines 1040-1054 as in `mainW_quasilocal_diagonalization_sharp`, and the first
bound of lines 954-958, `P(x ∈ 𝓡) ≤ ∑_{m ≥ 8} k_m γ^{k_m/3}` for every site `x`. The number `1.1·10⁻¹¹` follows in
`fastW_quasilocal_diagonalization_cover`. -/
theorem fastW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        DiagonalStructureOn (fastW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) B U ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) :=
  by exact SpinCorrelations.Provider.fastW_quasilocal_diagonalization_sharp hγ hγ8 hn

end SpinCorrelations

end
