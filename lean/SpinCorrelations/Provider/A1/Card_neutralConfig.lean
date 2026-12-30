module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions

@[expose] public section

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof of `SpinCorrelations.card_neutralConfig`. -/
theorem Provider.card_neutralConfig {n : ℕ} (hn : Even n) :
    Fintype.card (NeutralConfig n) = n.choose (n / 2) := by
  have hm : ∀ σ : Config n,
      magnetization σ = 2 * ((Finset.univ.filter fun x => σ x = true).card : ℤ) - n := by
    intro σ
    have h1 : magnetization σ = ∑ x, (2 * (if σ x = true then (1 : ℤ) else 0) - 1) := by
      unfold magnetization
      refine Finset.sum_congr rfl fun x _ => ?_
      cases h : σ x <;> simp [spin]
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  obtain ⟨k, rfl⟩ := hn
  have hk : (k + k) / 2 = k := by omega
  rw [hk]
  have : Fintype.card (NeutralConfig (k + k)) =
      Fintype.card {s : Finset (Fin (k + k)) // s.card = k} := by
    refine Fintype.card_congr ⟨fun σ => ⟨Finset.univ.filter fun x => σ.1 x = true, ?_⟩,
      fun s => ⟨fun x => decide (x ∈ s.1), ?_⟩, ?_, ?_⟩
    · have := σ.2
      rw [hm] at this
      push_cast at this
      omega
    · rw [hm]
      simp [s.2]
      ring
    · intro σ
      ext x
      simp
    · intro s
      ext x
      simp
  rw [this, Fintype.card_finset_len, Fintype.card_fin]

end SpinCorrelations

end
