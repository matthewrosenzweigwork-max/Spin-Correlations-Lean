module

public import SpinCorrelations.Lib.Matrix.PQBasis
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.PosDef

/-! `K(v,t)` in the basis `p, q`, and the spectrum of a Hermitian dilation (lines 503-512, 532-533). Valid for `m ≥ 1` and all real `t`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

theorem signDot_not (s : SignVec m) (v : Fin m → ℝ) : signDot (fun k => !s k) v = -signDot s v := by
  unfold signDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [spin, h]

theorem diagonal_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (s : ι) :
    diagonal f *ᵥ ket s = f s • ket s := by
  ext i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

/-- Lines 503-504: `diag(s·v) p_j = d_j q_j`. -/
theorem diagonal_mulVec_pVec (v : Fin m → ℝ) (j : ℕ) :
    diagonal (fun s => (signDot s v : ℂ)) *ᵥ pVec m j = (signDot (signSeq m j) v : ℂ) • qVec m j := by
  simp only [pVec, qVec, mulVec_smul, mulVec_add, diagonal_mulVec_ket, signDot_not, smul_sub, smul_add]
  simp only [Complex.ofReal_neg, neg_smul, smul_neg, sub_eq_add_neg, smul_smul, mul_comm]

/-- Lines 503-504: `diag(s·v) q_j = d_j p_j`. -/
theorem diagonal_mulVec_qVec (v : Fin m → ℝ) (j : ℕ) :
    diagonal (fun s => (signDot s v : ℂ)) *ᵥ qVec m j = (signDot (signSeq m j) v : ℂ) • pVec m j := by
  simp only [pVec, qVec, mulVec_smul, mulVec_sub, diagonal_mulVec_ket, signDot_not, smul_sub, smul_add]
  simp only [Complex.ofReal_neg, neg_smul, smul_neg, sub_eq_add_neg, neg_neg, smul_smul, mul_comm]

theorem braket_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (φ ψ : ι → ℂ) : braket φ (A *ᵥ ψ) = braket (Aᴴ *ᵥ φ) ψ := by
  unfold braket
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem braket_pVec_opV_qVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (pVec m i) (opV m *ᵥ qVec m j) = if i = j + 1 then 1 else 0 := by
  rcases hj.2.eq_or_lt with h | h
  · rw [h, opV_mulVec_qVec_last hm, ite_eq_right (by have := hi.2; omega)]; simp [braket]
  · rw [opV_mulVec_qVec hm hj.1 h, braket_pVec_pVec hm hi ⟨by omega, h⟩]

theorem braket_qVec_opV_pVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (qVec m i) (opV m *ᵥ pVec m j) = if j = i + 1 then 1 else 0 := by
  rw [braket_mulVec, opV_isHermitian m, ← star_braket, braket_pVec_opV_qVec hm hj hi]
  split_ifs <;> simp

theorem braket_pVec_opV_pVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (pVec m i) (opV m *ᵥ pVec m j) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_add, opV_mulVec_pVec_one hm]; simp [braket]
  · rw [opV_mulVec_pVec hm hk hj.2, braket_pVec_qVec hm hi ⟨hk, by have := hj.2; omega⟩]

theorem braket_qVec_opV_qVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (qVec m i) (opV m *ᵥ qVec m j) = 0 := by
  rcases hj.2.eq_or_lt with h | h
  · rw [h, opV_mulVec_qVec_last hm]; simp [braket]
  · rw [opV_mulVec_qVec hm hj.1 h, braket_qVec_pVec hm hi ⟨by omega, h⟩]

theorem conjTranspose_pqMat_mul_mul_apply (A : Matrix (SignVec m) (SignVec m) ℂ) (a b : Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1))) :
    ((pqMat m)ᴴ * A * pqMat m) a b = braket (fun s => pqMat m s a) (A *ᵥ fun s => pqMat m s b) := by
  rw [Matrix.mul_assoc]; rfl

/-- Lines 503-511: in the basis `p_1, …, p_D, q_1, …, q_D`, `K(v,t)` is `[[0,M],[M*,0]]` with `M = diag(d) + tS`. -/
theorem opK_block (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    (pqMat m)ᴴ * opK v t * pqMat m = fromBlocks 0 (matM v t) (matM v t)ᴴ 0 := by
  ext a b
  rw [conjTranspose_pqMat_mul_mul_apply]
  unfold opK
  rcases a with i | i <;> rcases b with j | j
  · change braket (pVec m (i + 1)) (_ *ᵥ pVec m (j + 1)) = 0
    rw [add_mulVec, smul_mulVec, diagonal_mulVec_pVec, braket_add_right, braket_smul_right, braket_smul_right,
      braket_pVec_qVec hm (mem_Icc_succ i) (mem_Icc_succ j), braket_pVec_opV_pVec hm (mem_Icc_succ i) (mem_Icc_succ j)]
    simp
  · change braket (pVec m (i + 1)) (_ *ᵥ qVec m (j + 1)) = matM v t i j
    rw [add_mulVec, smul_mulVec, diagonal_mulVec_qVec, braket_add_right, braket_smul_right, braket_smul_right,
      braket_pVec_pVec hm (mem_Icc_succ i) (mem_Icc_succ j), braket_pVec_opV_qVec hm (mem_Icc_succ i) (mem_Icc_succ j)]
    unfold matM
    by_cases h : i = j <;> simp [h]
    simp [Fin.ext_iff.not.1 h]
  · change braket (qVec m (i + 1)) (_ *ᵥ pVec m (j + 1)) = star (matM v t j i)
    rw [add_mulVec, smul_mulVec, diagonal_mulVec_pVec, braket_add_right, braket_smul_right, braket_smul_right,
      braket_qVec_qVec hm (mem_Icc_succ i) (mem_Icc_succ j), braket_qVec_opV_pVec hm (mem_Icc_succ i) (mem_Icc_succ j)]
    unfold matM
    by_cases h : i = j
    · simp [h]
    · have h' : ¬ (i : ℕ) = j := Fin.ext_iff.not.1 h
      by_cases h2 : (j : ℕ) = i + 1 <;> simp [h', h2, Ne.symm h]
  · change braket (qVec m (i + 1)) (_ *ᵥ qVec m (j + 1)) = 0
    rw [add_mulVec, smul_mulVec, diagonal_mulVec_qVec, braket_add_right, braket_smul_right, braket_smul_right,
      braket_qVec_pVec hm (mem_Icc_succ i) (mem_Icc_succ j), braket_qVec_opV_qVec hm (mem_Icc_succ i) (mem_Icc_succ j)]
    simp

/-- A block form in an orthonormal basis, solved for the operator. -/
theorem eq_of_block (hm : 1 ≤ m) {A : Matrix (SignVec m) (SignVec m) ℂ} {B}
    (h : (pqMat m)ᴴ * A * pqMat m = B) : A = pqMat m * B * (pqMat m)ᴴ := by
  rw [← h]
  simp only [← Matrix.mul_assoc]
  rw [pqMat_mul_conjTranspose hm, Matrix.one_mul, Matrix.mul_assoc, pqMat_mul_conjTranspose hm, Matrix.mul_one]

theorem charpoly_opK_eq_block (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    (opK v t).charpoly = (fromBlocks 0 (matM v t) (matM v t)ᴴ 0).charpoly := by
  have e : Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1)) ≃ SignVec m := Fintype.equivOfCardEq (card_pq hm).symm
  have h1 := eq_of_block hm (opK_block hm v t)
  -- reindex the rectangular change of basis to a square one
  set B := fromBlocks 0 (matM v t) (matM v t)ᴴ 0 with hB
  set U := (pqMat m).submatrix id e.symm with hU
  have h2 : opK v t = U * (B.submatrix e.symm e.symm) * Uᴴ := by
    rw [hU, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, h1]
  have h3 : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, pqMat_conjTranspose_mul hm, submatrix_one_equiv]
  rw [h2, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_one]
  exact charpoly_reindex e B

/-- The characteristic polynomial of `[[0,M],[M*,0]]` at `x` is that of `M*M` at `x²`. -/
theorem charpoly_dilation {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (fromBlocks 0 M Mᴴ 0).charpoly = (Mᴴ * M).charpoly.comp (X ^ 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {x | x ≠ 0}) ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro x (hx : x ≠ 0)
  have h1 : scalar (ι ⊕ ι) x - fromBlocks 0 M Mᴴ 0 = fromBlocks (scalar ι x) (-M) (-Mᴴ) (scalar ι x) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [diagonal_apply]
  have hu : IsUnit x := isUnit_iff_ne_zero.2 hx
  change eval x _ = eval x _
  rw [eval_comp, eval_pow, eval_X, eval_charpoly, eval_charpoly, h1]
  let _ : Invertible x := invertibleOfNonzero hx
  let _ : Invertible (scalar ι x) := ⟨scalar ι x⁻¹, by rw [← map_mul, inv_mul_cancel₀ hx, map_one], by rw [← map_mul, mul_inv_cancel₀ hx, map_one]⟩
  have h2 : ⅟(scalar ι x) = scalar ι x⁻¹ := rfl
  rw [det_fromBlocks₁₁, h2, ← det_mul]
  congr 1
  rw [mul_sub, ← map_mul, ← sq]
  congr 1
  rw [neg_mul, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc, (scalar_commute x (fun _ => mul_comm _ _) Mᴴ).eq, mul_assoc Mᴴ, ← map_mul,
    mul_inv_cancel₀ hx, map_one, mul_one]

open scoped ComplexOrder in
/-- The eigenvalues of a Hermitian dilation, with multiplicity: the singular values of `M` and their negatives. -/
theorem roots_charpoly_dilation {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (fromBlocks 0 M Mᴴ 0).charpoly.roots =
      Finset.univ.val.map (fun i => ((√((isHermitian_conjTranspose_mul_self M).eigenvalues i) : ℝ) : ℂ)) +
        Finset.univ.val.map (fun i => ((-√((isHermitian_conjTranspose_mul_self M).eigenvalues i) : ℝ) : ℂ)) := by
  set H := isHermitian_conjTranspose_mul_self M with hH
  have h0 : ∀ i, 0 ≤ H.eigenvalues i := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have h1 : (fromBlocks 0 M Mᴴ 0).charpoly =
      (∏ i, (X - C ((√(H.eigenvalues i) : ℝ) : ℂ))) * ∏ i, (X - C ((-√(H.eigenvalues i) : ℝ) : ℂ)) := by
    rw [charpoly_dilation, H.charpoly_eq, prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : ((H.eigenvalues i : ℝ) : ℂ) = ((√(H.eigenvalues i) : ℝ) : ℂ) * ((√(H.eigenvalues i) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h0 i)]
    simp only [sub_comp, X_comp, C_comp, RCLike.ofReal_eq_complex_ofReal]
    rw [h2, Complex.ofReal_neg, C_mul, C_neg]
    ring
  have h3 : ∀ f : ι → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := fun f => by
    have := roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rwa [Multiset.map_map] at this
  rw [h1, roots_mul (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)),
    h3, h3]

/-- Lines 532-533: the eigenvalues of `K(v,t)`, with multiplicity, are the singular values of `M` and their negatives. -/
theorem roots_charpoly_opK (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    (opK v t).charpoly.roots =
      Finset.univ.val.map (fun i => ((√((isHermitian_conjTranspose_mul_self (matM v t)).eigenvalues i) : ℝ) : ℂ)) +
        Finset.univ.val.map (fun i => ((-√((isHermitian_conjTranspose_mul_self (matM v t)).eigenvalues i) : ℝ) : ℂ)) := by
  rw [charpoly_opK_eq_block hm, roots_charpoly_dilation]

end SpinCorrelations

end
