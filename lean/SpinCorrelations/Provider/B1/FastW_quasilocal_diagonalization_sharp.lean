module

public import SpinCorrelations.Lib.Rot.Families3
public import SpinCorrelations.Lib.Prob.BadSeries
public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.fastW_quasilocal_diagonalization_sharp`. -/
theorem Provider.fastW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        DiagonalStructureOn (fastW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) B U ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := by
  rw [fastW_eq]
  have h := (fastFamily 0).section_three (fun _ => mul_zero _) hγ hγ8 n
  exact ⟨badEvent γ, _, fun α _ hα1 => h.2.2.2.1 α hα1, h.2.2.2.2, fun x => (prob_mem_coveredSites_badEvent_aux hγ hγ8).2.2.1 n x⟩

end SpinCorrelations

end
