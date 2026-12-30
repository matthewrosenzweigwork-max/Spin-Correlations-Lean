module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Card_neutralConfig

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.nonempty_neutralConfig`. -/
theorem Provider.nonempty_neutralConfig {n : ℕ} (hn : Even n) : Nonempty (NeutralConfig n) := by
  rw [← Fintype.card_pos_iff, card_neutralConfig hn]
  exact Nat.choose_pos (Nat.div_le_self n 2)

end SpinCorrelations

end

