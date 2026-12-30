module

public import SpinCorrelations.Lib.Matrix.VecNorm
public import SpinCorrelations.Lib.Matrix.EdgeState
public import SpinCorrelations.Lib.Chain.EigenBasics
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! `F(v) = ∏_j |s^j·v|` against `s_min(M)` and against the gap of `K(v,t)` (lines 825-847, 924). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### `|det M|` and the least singular value -/

section det
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_le_pow_card_real {s : Finset ι} {f : ι → ℝ} {c : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ s.card := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ h0 h

theorem abs_eigenvalues_le_norm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) : |hA.eigenvalues i| ≤ ‖A‖ := by
  have h1 := vnorm_mulVec_le A ⇑(hA.eigenvectorBasis i)
  have h2 : vnorm ⇑(hA.eigenvectorBasis i) = 1 := vnorm_of_unit ((braket_eigenvectorBasis hA i i).trans (ite_eq_left rfl))
  rwa [mulVec_eigenvectorBasis_ofReal, vnorm_smul, h2, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1

/-- `|det M|` is the product of the singular values, at most `‖M‖^{D-1} s_min(M)`. -/
theorem norm_det_le [Nonempty ι] (M : Matrix ι ι ℂ) : ‖M.det‖ = ∏ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i) ∧
    ‖M.det‖ ≤ ‖M‖ ^ (Fintype.card ι - 1) * sMin M := by
  set hA := isHermitian_conjTranspose_mul_self M
  have h0 : ∀ i, 0 ≤ hA.eigenvalues i := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have h1 : ‖M.det‖ = ∏ i, √(hA.eigenvalues i) := by
    rw [← Real.sqrt_prod _ fun i _ => h0 i]
    refine (Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ => h0 i) (norm_nonneg _)).2 ?_ |>.symm
    have h2 := hA.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h2
    rw [← sq]
    exact Complex.ofReal_injective (by rw [Complex.ofReal_prod, Complex.ofReal_pow]; exact h2.symm)
  refine ⟨h1, ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => √(hA.eigenvalues i))
  have h2 : sMin M = √(hA.eigenvalues i) := hi.symm
  rw [h1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), h2]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine (prod_le_pow_card_real (c := ‖M‖) (fun j _ => Real.sqrt_nonneg _) fun j _ => ?_).trans (le_of_eq ?_)
  · refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]
    exact (le_abs_self _).trans (abs_eigenvalues_le_norm hA j)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

end det

variable {m : ℕ}

theorem formProduct_eq_prod_fin (v : Fin m → ℝ) : formProduct v = ∏ j : Fin (2 ^ (m - 1)), |signDot (signSeq m (j + 1)) v| := by
  unfold formProduct
  rw [Fin.prod_univ_eq_prod_range fun j => |signDot (signSeq m (j + 1)) v|, Finset.range_eq_Ico, Finset.prod_Ico_add' (fun j => |signDot (signSeq m j) v|) 0 _ 1]
  exact Finset.prod_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) fun _ _ => rfl

theorem norm_matM_zero_le (m : ℕ) (t : ℝ) : ‖matM (0 : Fin m → ℝ) t‖ ≤ |t| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg t) |>.2
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul_matM_zero, l2_opNorm_diagonal, sq_abs]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg t)).2 fun j => ?_
  rw [Complex.norm_real]
  split_ifs
  · rw [Real.norm_of_nonneg (sq_nonneg t)]
  · rw [norm_zero]; exact sq_nonneg t

/-- Lines 825-829, (2.29): `F(v) = |det M| ≤ ‖M‖^{D-1} s_min(M)`, `|det M|` is the product of the singular values, and `‖M‖ ≤ c + |t|` if `|s^j·v| ≤ c`
for all `j`. -/
theorem formProduct_le_sMin (v : Fin m → ℝ) (t : ℝ) :
    formProduct v = ‖(matM v t).det‖ ∧ ‖(matM v t).det‖ = ∏ i, √((isHermitian_conjTranspose_mul_self (matM v t)).eigenvalues i) ∧
      ‖(matM v t).det‖ ≤ ‖matM v t‖ ^ (2 ^ (m - 1) - 1) * sMin (matM v t) ∧
      ∀ c, 0 ≤ c → (∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ c) → ‖matM v t‖ ≤ c + |t| := by
  have : Nonempty (Fin (2 ^ (m - 1))) := ⟨⟨0, by positivity⟩⟩
  have h1 := norm_det_le (matM v t)
  rw [Fintype.card_fin] at h1
  refine ⟨?_, h1.1, h1.2, fun c hc hd => ?_⟩
  · have h2 : (matM v t).det = ∏ j : Fin (2 ^ (m - 1)), (signDot (signSeq m (j + 1)) v : ℂ) := by
      rw [det_of_isLowerTriangular]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [matM]
      · intro i j hij
        have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
        have h3 : ¬((i : ℕ) = j + 1) := by have := Fin.lt_def.1 hij'; omega
        simp [matM, hij'.ne, h3]
    rw [h2, norm_prod, formProduct_eq_prod_fin]
    exact Finset.prod_congr rfl fun j _ => (Complex.norm_real _).symm
  · rw [matM_eq_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_diagonal_signSeq_le v hc hd) (norm_matM_zero_le m t))

/-- Line 924: the two central eigenvalues of `K(v,t)` are `± s_min(M)`: they are two members of the multiset of eigenvalues, every other
eigenvalue has at least their modulus, and their distance is `2 s_min(M)`. This includes `m = 1`. -/
theorem central_pair_spacing (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    (∃ others : Multiset ℝ, (opK v t).charpoly.roots = (({sMin (matM v t), -sMin (matM v t)} + others : Multiset ℝ)).map Complex.ofReal ∧
      ∀ E ∈ others, sMin (matM v t) ≤ |E|) ∧ |sMin (matM v t) - -sMin (matM v t)| = 2 * sMin (matM v t) := by
  refine ⟨⟨_, roots_charpoly_opK_central hm v t, fun E hE => ?_⟩, ?_⟩
  · rcases Multiset.mem_add.1 hE with hE | hE
    · exact (sMin_le_of_mem_upperLevels hE).trans (le_abs_self E)
    · obtain ⟨E', hE', rfl⟩ := Multiset.mem_map.1 hE
      rw [abs_neg]; exact (sMin_le_of_mem_upperLevels hE').trans (le_abs_self E')
  · rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg zero_le_two (sMin_nonneg v t))]

end SpinCorrelations

end
