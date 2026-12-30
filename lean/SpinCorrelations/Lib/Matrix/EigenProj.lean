module

public import SpinCorrelations.Lib.Matrix.SpectralProj
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Ordered eigenvalues of a measurable Hermitian family are measurable (Weyl), and the projection onto the eigenspace of the `k`-th one is the finite
product over `j` of `1` if `λ_j = λ_k` and `(A - λ_j)/(λ_k - λ_j)` otherwise; ties are allowed (lines 970-975). -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

/-! ### Measurability of matrix operations -/

section measurable
variable {Ω : Type*} [MeasurableSpace Ω] {ι κ ρ : Type*}

theorem measurable_matMul [Fintype κ] {A : Ω → Matrix ι κ ℂ} {B : Ω → Matrix κ ρ ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω :=
  Measurable.of_eval_matrix _ fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ => hA.eval_matrix.mul hB.eval_matrix

theorem measurable_matAdd {A B : Ω → Matrix ι κ ℂ} (hA : Measurable A) (hB : Measurable B) : Measurable fun ω => A ω + B ω :=
  Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix.add hB.eval_matrix

theorem measurable_matSub {A B : Ω → Matrix ι κ ℂ} (hA : Measurable A) (hB : Measurable B) : Measurable fun ω => A ω - B ω :=
  Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix.sub hB.eval_matrix

theorem measurable_matSmul {c : Ω → ℂ} {B : Ω → Matrix ι κ ℂ} (hc : Measurable c) (hB : Measurable B) : Measurable fun ω => c ω • B ω :=
  Measurable.of_eval_matrix _ fun _ _ => hc.mul hB.eval_matrix

theorem measurable_trace [Fintype ι] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) : Measurable fun ω => (A ω).trace := by
  unfold Matrix.trace
  exact Finset.measurable_fun_sum _ fun k _ => hA.eval_matrix

end measurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
/-- Weyl's inequality for the ordered eigenvalues of Hermitian matrices. -/
theorem abs_eigenvalues₀_sub_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ := by
  refine (LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace k).trans (le_of_eq ?_)
  rw [Matrix.l2_opNorm_def, ← map_sub]; rfl

omit [DecidableEq ι] in
open scoped Matrix.Norms.Elementwise in
theorem elementwise_norm_le_sum (A : Matrix ι ι ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  refine (Matrix.norm_le_iff (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)).2 fun i j => ?_
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))

theorem abs_eigenvalues₀_sub_le_sum {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ √(Fintype.card ι * Fintype.card ι) * ∑ i, ∑ j, ‖A i j - B i j‖ :=
  (abs_eigenvalues₀_sub_le hA hB k).trans ((l2_opNorm_le_sqrt_card_mul_norm (A - B)).trans
    (mul_le_mul_of_nonneg_left (elementwise_norm_le_sum (A - B)) (Real.sqrt_nonneg _)))

theorem continuous_eigenvalues₀ (k : Fin (Fintype.card ι)) :
    Continuous fun B : {B : Matrix ι ι ℂ // B.IsHermitian} => B.2.eigenvalues₀ k := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have hc : Continuous fun C : {B : Matrix ι ι ℂ // B.IsHermitian} =>
      √(Fintype.card ι * Fintype.card ι) * ∑ i, ∑ j, ‖C.1 i j - B.1 i j‖ := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_subtypeVal (p := fun B : Matrix ι ι ℂ => B.IsHermitian)).matrix_elem i j).sub continuous_const).norm
  have h0 := hc.tendsto B
  simp only [sub_self, norm_zero, Finset.sum_const_zero, mul_zero] at h0
  exact squeeze_zero (fun _ => dist_nonneg) (fun C => abs_eigenvalues₀_sub_le_sum C.2 B.2 k) h0

theorem measurable_eigenvalues₀_subtype (k : Fin (Fintype.card ι)) :
    Measurable fun B : {B : Matrix ι ι ℂ // B.IsHermitian} => B.2.eigenvalues₀ k :=
  (continuous_eigenvalues₀ k).measurable

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_hermitian_mk {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian) :
    Measurable fun ω => (⟨A ω, hH ω⟩ : {B : Matrix ι ι ℂ // B.IsHermitian}) := hA.subtype_mk

theorem measurable_eigenvalues₀_comp {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A)
    (hH : ∀ ω, (A ω).IsHermitian) (k : Fin (Fintype.card ι)) :
    Measurable ((fun B : {B : Matrix ι ι ℂ // B.IsHermitian} => B.2.eigenvalues₀ k) ∘
      fun ω => (⟨A ω, hH ω⟩ : {B : Matrix ι ι ℂ // B.IsHermitian})) :=
  (measurable_eigenvalues₀_subtype k).comp (measurable_hermitian_mk hA hH)

/-- The ordered eigenvalues of a measurable Hermitian family are measurable. -/
theorem measurable_eigenvalues₀ {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    (k : Fin (Fintype.card ι)) : Measurable fun ω => (hH ω).eigenvalues₀ k :=
  measurable_eigenvalues₀_comp hA hH k

/-! ### The product formula -/

open Classical in
/-- `∏_j (1 if λ_j = λ_k, else (A - λ_j)/(λ_k - λ_j))`, in the order of the labels (the factors commute). -/
noncomputable def eigProj {n : ℕ} (A : Matrix ι ι ℂ) (lam : Fin n → ℝ) (k : Fin n) : Matrix ι ι ℂ :=
  ((List.finRange n).map fun j => if lam j = lam k then 1 else (((lam k - lam j)⁻¹ : ℝ) : ℂ) • (A - (lam j : ℂ) • 1)).prod

theorem list_prod_mulVec {β : Type*} (l : List β) (f : β → Matrix ι ι ℂ) (c : β → ℂ) {φ : ι → ℂ} (h : ∀ j ∈ l, f j *ᵥ φ = c j • φ) :
    (l.map f).prod *ᵥ φ = (l.map c).prod • φ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, ih fun j hj => h j (List.mem_cons_of_mem _ hj), mulVec_smul,
      h a List.mem_cons_self, smul_smul, mul_comm]

/-- The product formula gives the spectral projection of the level `λ_k`, with or without ties, if the `λ_j` list all eigenvalues. -/
theorem isSpectralProjection_eigProj {n : ℕ} {A : Matrix ι ι ℂ} {lam : Fin n → ℝ}
    (h : ∀ (E : ℝ) (φ : ι → ℂ), φ ≠ 0 → A *ᵥ φ = (E : ℂ) • φ → ∃ j, lam j = E) (k : Fin n) :
    IsSpectralProjection A {lam k} (eigProj A lam k) := by
  classical
  intro E φ hφ
  have h1 : eigProj A lam k *ᵥ φ =
      ((List.finRange n).map fun j => if lam j = lam k then (1 : ℂ) else (((lam k - lam j)⁻¹ * (E - lam j) : ℝ) : ℂ)).prod • φ := by
    refine list_prod_mulVec _ _ _ fun j _ => ?_
    split_ifs
    · rw [one_mulVec, one_smul]
    · rw [smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hφ, ← sub_smul, smul_smul]
      push_cast; rfl
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · rw [Set.mem_singleton_iff] at hE
    subst hE
    rw [h1, List.prod_eq_one, one_smul]
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split_ifs with hj
    · rfl
    · rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hj)), Complex.ofReal_one]
  · by_cases h0 : φ = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, rfl⟩ := h E φ h0 hφ
    rw [h1, List.prod_eq_zero, zero_smul]
    refine List.mem_map.2 ⟨j, List.mem_finRange j, ?_⟩
    rw [ite_eq_right (by simpa using hE)]
    simp

theorem measurable_eigProj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {A : Ω → Matrix ι ι ℂ} {lam : Ω → Fin n → ℝ} (hA : Measurable A)
    (hl : ∀ k, Measurable fun ω => lam ω k) (k : Fin n) : Measurable fun ω => eigProj (A ω) (lam ω) k := by
  classical
  unfold eigProj
  induction List.finRange n with
  | nil => exact measurable_const
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    refine measurable_matMul (Measurable.ite (measurableSet_eq_fun (hl j) (hl k)) measurable_const ?_) ih
    exact measurable_matSmul (Complex.measurable_ofReal.comp ((hl k).sub (hl j)).inv)
      (measurable_matSub hA (measurable_matSmul (Complex.measurable_ofReal.comp (hl j)) measurable_const))

/-- Every eigenvalue is some ordered eigenvalue. -/
theorem exists_eigenvalues₀_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {E : ℝ} {φ : ι → ℂ} (h0 : φ ≠ 0) (hφ : A *ᵥ φ = (E : ℂ) • φ) :
    ∃ j, hA.eigenvalues₀ j = E := by
  classical
  by_contra hne
  push Not at hne
  have h1 := eigDiag_mulVec_of_eigenvector hA (fun x => if x = E then 0 else 1) hφ
  have h2 : eigDiag hA (fun x => if x = E then 0 else 1) = eigDiag hA fun _ => 1 :=
    ext_eigenvectorBasis hA fun i => by
      rw [eigDiag_mulVec_eigenvectorBasis, eigDiag_mulVec_eigenvectorBasis, ite_eq_right (show ¬ hA.eigenvalues i = E from hne _)]
  rw [h2, eigDiag_mulVec_of_eigenvector hA _ hφ] at h1
  simp at h1
  exact h0 h1

/-- The projection onto the eigenspace of the `k`-th ordered eigenvalue. -/
noncomputable def levelProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) : Matrix ι ι ℂ := eigProj A hA.eigenvalues₀ k

theorem isSpectralProjection_levelProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    IsSpectralProjection A {hA.eigenvalues₀ k} (levelProj hA k) :=
  isSpectralProjection_eigProj (fun _ _ h0 hφ => exists_eigenvalues₀_eq hA h0 hφ) k

theorem measurable_levelProj {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    (k : Fin (Fintype.card ι)) : Measurable fun ω => levelProj (hH ω) k :=
  measurable_eigProj hA (measurable_eigenvalues₀ hA hH) k

/-- The rank of the projection onto the `k`-th level is the multiplicity of this level. -/
theorem trace_levelProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    (levelProj hA k).trace = ((Finset.univ.filter fun j => hA.eigenvalues₀ j = hA.eigenvalues₀ k).card : ℂ) := by
  classical
  rw [(isSpectralProjection_levelProj hA k).trace_eq hA, hA.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map]
  congr 2

/-- Test case, repeated spectrum: for `A = 1` every factor is `1`, and the projection is the identity, of rank `card ι`. -/
example (k : Fin (Fintype.card ι)) : levelProj (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) k = 1 := by
  refine ext_eigenvectorBasis isHermitian_one fun i => ?_
  have h1 : ∀ φ : ι → ℂ, (1 : Matrix ι ι ℂ) *ᵥ φ = ((1 : ℝ) : ℂ) • φ := fun φ => by simp
  have h2 : (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).eigenvalues₀ k = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).eigenvalues j =
        (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).eigenvalues₀ k :=
      ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, by simp [IsHermitian.eigenvalues]⟩
    have h3 := mulVec_eigenvectorBasis_ofReal (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) j
    rw [h1] at h3
    have h4 : ⇑((isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).eigenvectorBasis j) ≠ 0 := fun h =>
      (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian).eigenvectorBasis.orthonormal.ne_zero j ((WithLp.ofLp_eq_zero 2).1 h)
    have h5 := smul_left_injective ℂ h4 h3
    rw [← hj]
    exact (Complex.ofReal_injective h5).symm
  rw [one_mulVec]
  exact (isSpectralProjection_levelProj isHermitian_one k 1 _ (h1 _)).1 h2.symm

end SpinCorrelations

end
