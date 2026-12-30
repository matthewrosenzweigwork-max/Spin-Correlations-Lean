module

public import SpinCorrelations.Basis.A2
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.Superposition

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.free_gap_le`. -/
theorem Provider.free_gap_le (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Disorder n) :
    (hamiltonian freeW γ ω).charpoly.roots.card = 2 ^ n ∧
      (∀ E ∈ (hamiltonian freeW γ ω).charpoly.roots, E.im = 0 ∧ |E.re| ≤ n) ∧
      gap (hamiltonian freeW γ ω) ≤ 2 * n / (2 ^ n - 1) := by
  obtain ⟨h1, h2, h3⟩ := roots_charpoly_freeW γ ω
  refine ⟨h2, fun E hE => ?_, gap_freeW_le γ hn ω⟩
  rw [h1] at hE
  obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hE
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact h3 σ⟩

end SpinCorrelations

end
