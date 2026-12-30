module

public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Definitions

/-! # Two orthonormal eigenvectors give two members of the spectrum, also inside a magnetization sector -/

@[expose] public section

namespace SpinCorrelations

open Matrix

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Coefficients of an eigenvector in the eigenbasis vanish at other eigenvalues. -/
theorem eigenvalue_eq_of_braket_ne_zero (hA : A.IsHermitian) {φ : ι → ℂ} {E : ℝ}
    (hφ : A *ᵥ φ = (E : ℂ) • φ) {i : ι} (h : braket (hA.eigenvectorBasis i) φ ≠ 0) : hA.eigenvalues i = E := by
  have h1 : braket (hA.eigenvectorBasis i) (A *ᵥ φ) = (hA.eigenvalues i : ℂ) * braket (hA.eigenvectorBasis i) φ := by
    have e : braket (hA.eigenvectorBasis i) (A *ᵥ φ) = braket (A *ᵥ ⇑(hA.eigenvectorBasis i)) φ := by
      unfold braket
      rw [star_mulVec, hA.eq, dotProduct_mulVec]
    rw [e, mulVec_eigenvectorBasis_ofReal, braket_smul_left, Complex.star_def, Complex.conj_ofReal]
  rw [hφ, braket_smul_right] at h1
  exact_mod_cast (mul_right_cancel₀ h h1).symm

/-- Expansion of an inner product in the eigenbasis. -/
theorem braket_eq_sum_eigenbasis (hA : A.IsHermitian) (φ ψ : ι → ℂ) :
    braket φ ψ = ∑ i, star (braket (hA.eigenvectorBasis i) φ) * braket (hA.eigenvectorBasis i) ψ := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 φ) (WithLp.toLp 2 ψ)
  have e : ∀ x y : EuclideanSpace ℂ ι, inner ℂ x y = braket ⇑x ⇑y := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  simp only [e] at h
  rw [show braket φ ψ = braket ⇑(WithLp.toLp 2 φ) ⇑(WithLp.toLp 2 ψ) from rfl, ← h]
  exact Finset.sum_congr rfl fun i _ => by rw [star_braket]

/-- Two orthonormal eigenvectors of a self-adjoint matrix belong to two members of the multiset of eigenvalues, also if
the eigenvalues coincide. -/
theorem pair_le_roots_of_orthonormal (hA : A.IsHermitian) {φ ψ : ι → ℂ} {E E' : ℝ} (h1 : braket φ φ = 1)
    (h2 : braket ψ ψ = 1) (h3 : braket φ ψ = 0) (hφ : A *ᵥ φ = (E : ℂ) • φ) (hψ : A *ᵥ ψ = (E' : ℂ) • ψ) :
    ({(E : ℂ), (E' : ℂ)} : Multiset ℂ) ≤ A.charpoly.roots := by
  obtain ⟨i, hi⟩ : ∃ i, braket (hA.eigenvectorBasis i) φ ≠ 0 := by
    by_contra h
    push Not at h
    rw [braket_eq_sum_eigenbasis hA] at h1
    simp [h] at h1
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ braket (hA.eigenvectorBasis j) ψ ≠ 0 := by
    by_contra h
    push Not at h
    have h4 : star (braket (hA.eigenvectorBasis i) φ) * braket (hA.eigenvectorBasis i) ψ = 0 := by
      rw [← h3, braket_eq_sum_eigenbasis hA φ ψ]
      exact (Finset.sum_eq_single (f := fun j => star (braket (hA.eigenvectorBasis j) φ) *
        braket (hA.eigenvectorBasis j) ψ) i (fun j _ hj => by simp only [h j hj, mul_zero])
        fun h => absurd (Finset.mem_univ i) h).symm
    have h5 : braket (hA.eigenvectorBasis i) ψ = 0 := (mul_eq_zero.1 h4).resolve_left (star_ne_zero.2 hi)
    rw [braket_eq_sum_eigenbasis hA] at h2
    refine zero_ne_one (Eq.trans (Finset.sum_eq_zero fun j _ => ?_).symm h2)
    by_cases hj : j = i
    · rw [hj, h5, mul_zero]
    · rw [h j hj, mul_zero]
  rw [hA.roots_charpoly_eq_eigenvalues]
  have h6 : ({i, j} : Finset ι).val ≤ Finset.univ.val := Finset.val_le_iff.2 (Finset.subset_univ _)
  have h7 := Multiset.map_le_map (f := (RCLike.ofReal ∘ hA.eigenvalues : ι → ℂ)) h6
  rw [Finset.insert_val_of_notMem (by simpa using hji.symm)] at h7
  have e : Multiset.map (RCLike.ofReal ∘ hA.eigenvalues : ι → ℂ) (i ::ₘ ({j} : Finset ι).val) =
      {(E : ℂ), (E' : ℂ)} := by
    rw [Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton]
    simp only [Function.comp, eigenvalue_eq_of_braket_ne_zero hA hφ hi, eigenvalue_eq_of_braket_ne_zero hA hψ hj]
    rfl
  rwa [e] at h7

theorem HasCloseLevels.gap_lt {δ : ℝ} (h : HasCloseLevels A δ) : gap A < δ := by
  obtain ⟨a, b, hab, hlt⟩ := h
  refine lt_of_le_of_lt ?_ hlt
  unfold gap
  refine csInf_le ⟨0, ?_⟩ ⟨a, b, hab, rfl⟩
  rintro _ ⟨a, b, _, rfl⟩
  exact norm_nonneg _

theorem HasCloseLevels.of_orthonormal (hA : A.IsHermitian) {φ ψ : ι → ℂ} {E E' δ : ℝ} (h1 : braket φ φ = 1)
    (h2 : braket ψ ψ = 1) (h3 : braket φ ψ = 0) (hφ : A *ᵥ φ = (E : ℂ) • φ) (hψ : A *ᵥ ψ = (E' : ℂ) • ψ)
    (hδ : |E - E'| < δ) : HasCloseLevels A δ :=
  ⟨E, E', pair_le_roots_of_orthonormal hA h1 h2 h3 hφ hψ, by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]⟩

omit [DecidableEq ι] in
/-- Restriction of a sum to the support of one factor. -/
theorem sum_subtype_of_support {p : ι → Prop} [DecidablePred p] {f : ι → ℂ} (h : ∀ i, ¬p i → f i = 0) :
    ∑ i : {i // p i}, f i = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f, Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬p i}))
    fun i _ => h i i.2, add_zero]

/-- A self-adjoint matrix without entries between different values of `g` has a unit eigenvector in the block of each
value that occurs. -/
theorem exists_eigenvector_in_block (hA : A.IsHermitian) {G : Type*} [DecidableEq G] {g : ι → G}
    (hg : ∀ i j, g i ≠ g j → A i j = 0) (i₀ : ι) :
    ∃ (χ : ι → ℂ) (E : ℝ), braket χ χ = 1 ∧ A *ᵥ χ = (E : ℂ) • χ ∧ ∀ i, g i ≠ g i₀ → χ i = 0 := by
  classical
  set B : Matrix {i // g i = g i₀} {i // g i = g i₀} ℂ := A.submatrix Subtype.val Subtype.val with hB
  have hBh : B.IsHermitian := hA.submatrix _
  set u := hBh.eigenvectorBasis ⟨i₀, rfl⟩ with hu
  set χ : ι → ℂ := fun i => if h : g i = g i₀ then u ⟨i, h⟩ else 0 with hχ
  have hout : ∀ i, g i ≠ g i₀ → χ i = 0 := fun i hi => by rw [hχ]; simp only [hi, dite_false]
  have hin : ∀ i : {i // g i = g i₀}, χ i = u i := fun i => by rw [hχ]; simp only [i.2, dite_true]
  refine ⟨χ, hBh.eigenvalues ⟨i₀, rfl⟩, ?_, ?_, hout⟩
  · have hu1 : braket ⇑u ⇑u = 1 := (braket_eigenvectorBasis hBh ⟨i₀, rfl⟩ ⟨i₀, rfl⟩).trans (by simp)
    rw [← hu1]
    unfold braket dotProduct
    rw [← sum_subtype_of_support (p := fun i => g i = g i₀) fun i hi => by rw [hout i hi, mul_zero]]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.star_apply, hin]
  · funext i
    have h1 : (A *ᵥ χ) i = ∑ j : {j // g j = g i₀}, A i j * u j := by
      unfold mulVec dotProduct
      rw [← sum_subtype_of_support (p := fun i => g i = g i₀) fun j hj => by rw [hout j hj, mul_zero]]
      exact Finset.sum_congr rfl fun j _ => by rw [hin]
    rw [h1, Pi.smul_apply]
    by_cases hi : g i = g i₀
    · have h2 := congrFun (mulVec_eigenvectorBasis_ofReal hBh ⟨i₀, rfl⟩) ⟨i, hi⟩
      rw [Pi.smul_apply] at h2
      rw [hin ⟨i, hi⟩]
      exact h2
    · rw [hout i hi, smul_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [hg i j (by rw [j.2]; exact hi), zero_mul]

end general

/-- Two orthonormal eigenvectors in the sector of magnetization `M` give two members of the spectrum of that block. -/
theorem HasCloseLevels.sector_of_orthonormal {n : ℕ} {A : Op n} (hA : A.IsHermitian) {M : ℤ} {φ ψ : Config n → ℂ}
    {E E' δ : ℝ} (hφM : ∀ σ, magnetization σ ≠ M → φ σ = 0) (hψM : ∀ σ, magnetization σ ≠ M → ψ σ = 0)
    (h1 : braket φ φ = 1) (h2 : braket ψ ψ = 1) (h3 : braket φ ψ = 0) (hφ : A *ᵥ φ = (E : ℂ) • φ)
    (hψ : A *ᵥ ψ = (E' : ℂ) • ψ) (hδ : |E - E'| < δ) : HasCloseLevels (sectorPart M A) δ := by
  have hb : ∀ φ ψ : Config n → ℂ, (∀ σ, magnetization σ ≠ M → ψ σ = 0) →
      braket (fun σ : {σ : Config n // magnetization σ = M} => φ σ) (fun σ => ψ σ) = braket φ ψ := fun φ ψ h => by
    unfold braket dotProduct
    exact sum_subtype_of_support (p := fun σ : Config n => magnetization σ = M)
      (f := fun σ => star φ σ * ψ σ) fun σ hσ => by rw [h σ hσ, mul_zero]
  have he : ∀ (φ : Config n → ℂ) (E : ℝ), (∀ σ, magnetization σ ≠ M → φ σ = 0) → A *ᵥ φ = (E : ℂ) • φ →
      sectorPart M A *ᵥ (fun σ : {σ : Config n // magnetization σ = M} => φ σ) = (E : ℂ) • (fun σ : {σ : Config n // magnetization σ = M} => φ σ) := by
    intro φ E h hE
    funext σ
    change _ = ((E : ℂ) • φ) σ
    rw [← hE]
    unfold mulVec dotProduct
    exact sum_subtype_of_support (p := fun σ : Config n => magnetization σ = M)
      (f := fun τ => A σ τ * φ τ) fun τ hτ => by rw [h τ hτ, mul_zero]
  exact HasCloseLevels.of_orthonormal (hA.submatrix _) ((hb φ φ hφM).trans h1) ((hb ψ ψ hψM).trans h2)
    ((hb φ ψ hψM).trans h3) (he φ E hφM hφ) (he ψ E' hψM hψ) hδ

end SpinCorrelations

end
