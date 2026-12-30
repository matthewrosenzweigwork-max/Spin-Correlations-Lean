module

public import SpinCorrelations.Basis.C1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- Proof of `SpinCorrelations.obstructionDist_add_le`. -/
theorem Provider.obstructionDist_add_le {n : ℕ} (h : 0 < obstructionDist n) :
    obstructionDist n + obstructionWordLen n ≤ n := by
  have h1 : Nat.log 2 (obstructionDist n) ≤ Nat.log 2 n :=
    Nat.log_mono_right ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have h2 := Nat.log_le_clog 2 n
  unfold obstructionWordLen wordLen
  unfold obstructionDist at *
  omega

end SpinCorrelations

end
