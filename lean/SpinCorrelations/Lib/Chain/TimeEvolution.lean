module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Matrix.PQBasis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The Heisenberg evolution: unitarity and conserved operators (lines 1685-1686) -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {H : Op n}

/-- `e^{itH}`. -/
noncomputable def evol (H : Op n) (t : ℝ) : Op n := NormedSpace.exp ((Complex.I * t) • H)

theorem evol_mul_neg (H : Op n) (t : ℝ) : evol H t * NormedSpace.exp ((-(Complex.I * t)) • H) = 1 ∧
    NormedSpace.exp ((-(Complex.I * t)) • H) * evol H t = 1 := by
  unfold evol
  have h : Commute ((Complex.I * t) • H) ((-(Complex.I * t)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ h, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ h.symm, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

theorem conjTranspose_evol (hH : H.IsHermitian) (t : ℝ) :
    (evol H t)ᴴ = NormedSpace.exp ((-(Complex.I * t)) • H) := by
  unfold evol
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  congr 2
  simp

theorem heisenberg_eq (hH : H.IsHermitian) (t : ℝ) (O : Op n) :
    heisenberg H t O = evol H t * O * (evol H t)ᴴ := by
  rw [conjTranspose_evol hH]; rfl

theorem evol_mul_conjTranspose (hH : H.IsHermitian) (t : ℝ) :
    evol H t * (evol H t)ᴴ = 1 ∧ (evol H t)ᴴ * evol H t = 1 := by
  rw [conjTranspose_evol hH]; exact evol_mul_neg H t

/-- A conserved operator does not change in time. -/
theorem heisenberg_of_commute {O : Op n} (h : Commute O H) (t : ℝ) : heisenberg H t O = O := by
  have h1 : Commute O (NormedSpace.exp ((Complex.I * t) • H)) := (h.smul_right _).exp_right
  unfold heisenberg
  rw [← h1.eq, Matrix.mul_assoc]
  exact (congrArg _ (evol_mul_neg H t).1).trans (Matrix.mul_one O)

theorem heisenberg_add (t : ℝ) (O O' : Op n) : heisenberg H t (O + O') = heisenberg H t O + heisenberg H t O' := by
  simp only [heisenberg, Matrix.mul_add, Matrix.add_mul]

theorem heisenberg_sub (t : ℝ) (O O' : Op n) : heisenberg H t (O - O') = heisenberg H t O - heisenberg H t O' := by
  simp only [heisenberg, Matrix.mul_sub, Matrix.sub_mul]

theorem heisenberg_smul (t : ℝ) (c : ℂ) (O : Op n) : heisenberg H t (c • O) = c • heisenberg H t O := by
  simp only [heisenberg, Matrix.mul_smul, Matrix.smul_mul]

/-- The evolution of a product with a conserved operator. -/
theorem heisenberg_mul_of_commute {O Q : Op n} (hQ : Commute Q H) (t : ℝ) :
    heisenberg H t (O * Q) = heisenberg H t O * Q := by
  have h1 : Commute Q (NormedSpace.exp ((-(Complex.I * t)) • H)) := (hQ.smul_right _).exp_right
  simp only [heisenberg, Matrix.mul_assoc]
  rw [h1.eq]

theorem norm_unitary_mul_mul_le {U A : Op n} (hU : U * Uᴴ = 1) : ‖U * A * Uᴴ‖ ≤ ‖A‖ := by
  have h1 : ‖Uᴴ‖ * ‖Uᴴ‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, hU]
    have := l2_opNorm_diagonal (𝕜 := ℂ) (fun _ : Config n => (1 : ℂ))
    rw [diagonal_one] at this
    rw [this]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 : ‖Uᴴ‖ ≤ 1 := by nlinarith [norm_nonneg Uᴴ]
  have h3 : ‖U‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose] at h2
  calc ‖U * A * Uᴴ‖ ≤ ‖U‖ * ‖A‖ * ‖Uᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

theorem norm_heisenberg_le (hH : H.IsHermitian) (t : ℝ) (O : Op n) : ‖heisenberg H t O‖ ≤ ‖O‖ := by
  rw [heisenberg_eq hH]; exact norm_unitary_mul_mul_le (evol_mul_conjTranspose hH t).1

theorem conjTranspose_heisenberg (hH : H.IsHermitian) (t : ℝ) (O : Op n) :
    (heisenberg H t O)ᴴ = heisenberg H t Oᴴ := by
  rw [heisenberg_eq hH, heisenberg_eq hH, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem norm_apply_le_l2 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have h1 : ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ ι)‖ = 1 := by
    simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ ι) i
  have h3 : (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := by rw [mulVec_single_one]; rfl
  exact (congrArg norm h3).symm.le.trans h2

end SpinCorrelations

end
