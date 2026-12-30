module

public import SpinCorrelations.Lib.Chain.Magnet
public import SpinCorrelations.Lib.Chain.RealSymm
public import SpinCorrelations.Definitions

/-! # The two-site operator `J` (lines 211-219) -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

theorem opJ_isHermitian : opJ.IsHermitian := by
  unfold opJ Matrix.IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, ketbra_conjTranspose, ketbra_conjTranspose]
  simp only [Complex.star_def, Complex.conj_I, neg_smul]
  abel

theorem pair_ne : (![false, true] : Config 2) ≠ ![true, false] := by decide

theorem opJ_mul_opJ : opJ * opJ = diagonal fun σ : Config 2 => if σ 0 = σ 1 then (0 : ℂ) else 1 := by
  have h : opJ * opJ = ketbra (ket ![false, true]) (ket ![false, true]) +
      ketbra (ket ![true, false]) (ket ![true, false]) := by
    unfold opJ
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, ketbra_mul_ketbra, braket_ket,
      pair_ne, pair_ne.symm, ite_true, ite_false, zero_smul, smul_zero, one_smul]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    match_scalars <;> linear_combination -hI
  rw [h]
  ext σ τ
  simp only [Matrix.add_apply, ketbra, vecMulVec_apply, ket, Pi.star_apply, Pi.single_apply]
  revert σ τ
  have key : ∀ σ τ : Config 2, ((σ = ![false, true] ∧ τ = ![false, true]) ∨ (σ = ![true, false] ∧ τ = ![true, false])) ↔
      (σ = τ ∧ σ 0 ≠ σ 1) := by decide
  have key2 : ∀ σ : Config 2, ¬(σ = ![false, true] ∧ σ = ![true, false]) := by decide
  intro σ τ
  rw [diagonal_apply]
  have h1 := key σ τ
  have h2 := key2 σ
  by_cases a1 : σ = ![false, true] <;> by_cases a2 : τ = ![false, true] <;> by_cases a3 : σ = ![true, false] <;>
    by_cases a4 : τ = ![true, false] <;> by_cases a5 : σ = τ <;> by_cases a6 : σ 0 = σ 1 <;> simp_all

theorem norm_opJ : ‖opJ‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self opJ
  have h1 : ‖(diagonal fun σ : Config 2 => if σ 0 = σ 1 then (0 : ℂ) else 1 : Op 2)‖ = 1 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun σ => ?_) ?_
    · split_ifs <;> simp
    · have := norm_le_pi_norm (fun σ : Config 2 => if σ 0 = σ 1 then (0 : ℂ) else 1) ![false, true]
      simpa using this
  rw [opJ_isHermitian.eq, opJ_mul_opJ, h1] at h
  nlinarith [norm_nonneg opJ]

theorem opJ_preservesMagnetization : PreservesMagnetization opJ := by
  refine preservesMagnetization_iff.2 fun σ τ h => ?_
  have h1 : (σ = ![false, true] ∧ τ = ![true, false]) ∨ (σ = ![true, false] ∧ τ = ![false, true]) := by
    by_contra hc
    refine h ?_
    simp only [opJ, Matrix.sub_apply, Matrix.smul_apply, ketbra, vecMulVec_apply, ket, Pi.star_apply, Pi.single_apply]
    by_cases a1 : σ = ![false, true] <;> by_cases a2 : τ = ![false, true] <;> by_cases a3 : σ = ![true, false] <;>
      by_cases a4 : τ = ![true, false] <;> simp_all [pair_ne]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end SpinCorrelations

end
