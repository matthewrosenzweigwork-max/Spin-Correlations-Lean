module

public import SpinCorrelations.Basis.B1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.B1.MainW_quasilocal_diagonalization

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.mainW_dhhConclusions`. -/
theorem Provider.mainW_dhhConclusions :
    ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ α : ℝ, 0 < α → α < 1 →
      DHHConclusions (mainW 0) γ α (1 / 6) C :=
  ⟨2.001, fun _ hγ hγ8 α h0 h1 _ hn =>
    let ⟨U, h⟩ := mainW_quasilocal_diagonalization hγ hγ8 hn
    ⟨_, U, h α h0 h1⟩⟩

end SpinCorrelations

end
