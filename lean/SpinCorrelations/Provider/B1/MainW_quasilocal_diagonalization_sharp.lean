module

public import SpinCorrelations.Lib.Rot.Families3
public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_quasilocal_diagonalization_sharp`. -/
theorem Provider.mainW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U) ∧
        DiagonalStructureOn (mainW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) (badEvent γ) U := by
  rw [mainW_eq]
  have h := (mainFamily 0).section_three (fun _ => rfl) hγ hγ8 n
  exact ⟨_, fun α _ hα1 => h.2.2.2.1 α hα1, h.2.2.2.2⟩

end SpinCorrelations

end
