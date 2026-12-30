module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.B1.FastW_quasilocal_diagonalization_sharp
public import SpinCorrelations.Frozen.B1.Prob_mem_coveredSites_badEvent

@[expose] public section

namespace SpinCorrelations

open MeasureTheory

/-- Proof of `SpinCorrelations.fastW_quasilocal_diagonalization_cover`. -/
theorem Provider.fastW_quasilocal_diagonalization_cover {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} < 1.1 * (10 : ℝ) ^ (-11 : ℤ) :=
  let ⟨B, U, h, _, hx⟩ := fastW_quasilocal_diagonalization_sharp hγ hγ8 hn
  let ⟨_, _, _, h1, h2⟩ := prob_mem_coveredSites_badEvent hγ hγ8
  ⟨B, U, h, fun x => ((hx x).trans h1).trans_lt h2⟩

end SpinCorrelations

end
