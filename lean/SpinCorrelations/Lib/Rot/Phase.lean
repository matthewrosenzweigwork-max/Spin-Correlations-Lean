module

public import SpinCorrelations.Lib.Rot.Support
public import SpinCorrelations.Lib.Prob.FreeEigen
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! If the spectrum of `A` is simple and `U† A U` is diagonal, the unit eigenvectors of `A` are the vectors `U|σ⟩` up to
phases. -/

@[expose] public section

namespace SpinCorrelations

open Matrix Polynomial

variable {n : ℕ}

theorem HasSimpleSpectrum.injective_diagonal {d : Config n → ℂ} (h : HasSimpleSpectrum (diagonal d)) :
    Function.Injective d := by
  have e : (∏ σ, (X - C (d σ))).roots = Finset.univ.val.map d := by
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map d), Multiset.map_map]; rfl
  rw [HasSimpleSpectrum, charpoly_diagonal, e] at h
  exact fun σ τ hst => Multiset.inj_on_of_nodup_map h σ (Finset.mem_univ σ) τ (Finset.mem_univ τ) hst

/-- A unit eigenvector of a matrix with simple spectrum that `U` diagonalizes is a phase times some `U|σ⟩`. -/
theorem exists_eq_smul_mulVec_ket {A U : Op n} (hA : HasSimpleSpectrum A)
    (hU : U ∈ unitaryGroup (Config n) ℂ) (hd : (Uᴴ * A * U).IsDiag) {v : Config n → ℂ}
    (hv : braket v v = 1) (hE : ∃ E : ℝ, A *ᵥ v = (E : ℂ) • v) :
    ∃ (σ : Config n) (c : ℂ), star c * c = 1 ∧ v = c • (U *ᵥ ket σ) := by
  obtain ⟨E, hE⟩ := hE
  have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  obtain ⟨d, hd⟩ : ∃ d, Uᴴ * A * U = diagonal d := ⟨_, hd.diagonal_diag.symm⟩
  have hs : HasSimpleSpectrum (diagonal d) := by
    rw [← hd, HasSimpleSpectrum, mul_assoc, charpoly_mul_comm, mul_assoc, h1, mul_one]
    exact hA
  have hw : braket (Uᴴ *ᵥ v) (Uᴴ *ᵥ v) = 1 := by
    rw [← hv]
    simp only [braket, star_mulVec, conjTranspose_conjTranspose]
    rw [← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec]
  have he : diagonal d *ᵥ (Uᴴ *ᵥ v) = (E : ℂ) • (Uᴴ *ᵥ v) := by
    rw [← hd, mulVec_mulVec, mul_assoc, h1, mul_one, ← mulVec_mulVec, hE, mulVec_smul]
  obtain ⟨σ, c, hc, h⟩ := eigenvector_diagonal_eq_ket hs.injective_diagonal hw he
  refine ⟨σ, c, ?_, ?_⟩
  · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  · rw [← mulVec_smul, ← h, mulVec_mulVec, h1, one_mulVec]

end SpinCorrelations
