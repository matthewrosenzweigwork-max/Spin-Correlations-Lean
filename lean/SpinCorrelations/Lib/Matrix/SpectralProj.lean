module

public import SpinCorrelations.Definitions
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import Mathlib.LinearAlgebra.Trace

/-! Spectral projections of a Hermitian matrix: existence, uniqueness, norm of `A P`, trace, and the equal-rank identity
`‖P - Q‖ = ‖(1 - Q) P‖` (lines 527-528, 548-551). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Two matrices that agree on an eigenbasis of `A` are equal. -/
theorem ext_eigenvectorBasis (hA : A.IsHermitian) {B C : Matrix ι ι ℂ}
    (h : ∀ i, B *ᵥ ⇑(hA.eigenvectorBasis i) = C *ᵥ ⇑(hA.eigenvectorBasis i)) : B = C := by
  have h1 : B * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = C * (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, IsHermitian.eigenvectorUnitary_mulVec, h i]
  have h2 : (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  calc B = B * (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = C := by rw [h1, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem mulVec_eigenvectorBasis_ofReal (hA : A.IsHermitian) (i : ι) :
    A *ᵥ ⇑(hA.eigenvectorBasis i) = ((hA.eigenvalues i : ℝ) : ℂ) • ⇑(hA.eigenvectorBasis i) := by
  rw [hA.mulVec_eigenvectorBasis i]
  ext k; simp

open Classical in
/-- The function `f(A)`, by diagonalization. -/
noncomputable def eigDiag (hA : A.IsHermitian) (f : ℝ → ℂ) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => f (hA.eigenvalues i)) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ)

theorem eigDiag_mulVec_eigenvectorBasis (hA : A.IsHermitian) (f : ℝ → ℂ) (i : ι) :
    eigDiag hA f *ᵥ ⇑(hA.eigenvectorBasis i) = f (hA.eigenvalues i) • ⇑(hA.eigenvectorBasis i) := by
  unfold eigDiag
  rw [← mulVec_mulVec, IsHermitian.star_eigenvectorUnitary_mulVec, ← mulVec_mulVec, diagonal_mulVec_single, mul_one,
    ← IsHermitian.eigenvectorUnitary_mulVec, ← mulVec_smul]
  congr 1
  ext k; simp [Pi.single_apply]

/-- An eigenvector with eigenvalue `E` is an eigenvector of `f(A)` with eigenvalue `f(E)`. -/
theorem eigDiag_mulVec_of_eigenvector (hA : A.IsHermitian) (f : ℝ → ℂ) {E : ℝ} {ψ : ι → ℂ} (h : A *ᵥ ψ = (E : ℂ) • ψ) :
    eigDiag hA f *ᵥ ψ = f E • ψ := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hd : star U * A = diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    have h3 : A * U = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, diagonal_mulVec_single, IsHermitian.eigenvectorUnitary_mulVec, mulVec_eigenvectorBasis_ofReal,
        ← IsHermitian.eigenvectorUnitary_mulVec, ← mulVec_smul]
      congr 1
      ext k; simp [Pi.single_apply]
    calc star U * A = star U * (A * U) * star U := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = _ := by rw [h3, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h4 : ∀ i, (((hA.eigenvalues i : ℝ) : ℂ) - E) * (star U *ᵥ ψ) i = 0 := fun i => by
    have h5 := congrArg (star U *ᵥ ·) h
    simp only [mulVec_mulVec, hd, mulVec_smul] at h5
    have h6 := congrFun h5 i
    rw [← mulVec_mulVec, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h6
    rw [sub_mul, h6, sub_self]
  have h7 : diagonal (fun i => f (hA.eigenvalues i)) *ᵥ (star U *ᵥ ψ) = f E • (star U *ᵥ ψ) := by
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.1 (h4 i) with h8 | h8
    · rw [sub_eq_zero, Complex.ofReal_inj] at h8
      rw [h8]
    · rw [h8, mul_zero, mul_zero]
  unfold eigDiag
  rw [← hU, ← mulVec_mulVec, ← mulVec_mulVec, h7, mulVec_smul, mulVec_mulVec, h2, one_mulVec]

theorem eigDiag_mul (hA : A.IsHermitian) (f g : ℝ → ℂ) : eigDiag hA f * eigDiag hA g = eigDiag hA fun x => f x * g x := by
  refine ext_eigenvectorBasis hA fun i => ?_
  rw [← mulVec_mulVec, eigDiag_mulVec_eigenvectorBasis, mulVec_smul, eigDiag_mulVec_eigenvectorBasis, eigDiag_mulVec_eigenvectorBasis,
    smul_smul, mul_comm]

theorem eigDiag_id (hA : A.IsHermitian) : eigDiag hA (fun x => (x : ℂ)) = A :=
  ext_eigenvectorBasis hA fun i => by rw [eigDiag_mulVec_eigenvectorBasis, mulVec_eigenvectorBasis_ofReal]

theorem eigDiag_conjTranspose (hA : A.IsHermitian) (f : ℝ → ℂ) : (eigDiag hA f)ᴴ = eigDiag hA fun x => star (f x) := by
  unfold eigDiag
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose, ← star_eq_conjTranspose, star_star, Matrix.mul_assoc]
  rfl

theorem norm_eigDiag_le (hA : A.IsHermitian) (f : ℝ → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖f (hA.eigenvalues i)‖ ≤ c) : ‖eigDiag hA f‖ ≤ c := by
  unfold eigDiag
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 h

theorem trace_eigDiag (hA : A.IsHermitian) (f : ℝ → ℂ) : (eigDiag hA f).trace = ∑ i, f (hA.eigenvalues i) := by
  unfold eigDiag
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1
    from Unitary.coe_star_mul_self _, Matrix.one_mul, trace_diagonal]

open Classical in
/-- A spectral projection is the function `1_S` of `A`. -/
theorem IsSpectralProjection.eq_eigDiag {P : Matrix ι ι ℂ} {S : Set ℝ} (hA : A.IsHermitian) (hP : IsSpectralProjection A S P) :
    P = eigDiag hA fun x => if x ∈ S then 1 else 0 := by
  refine ext_eigenvectorBasis hA fun i => ?_
  rw [eigDiag_mulVec_eigenvectorBasis]
  have h := hP (hA.eigenvalues i) _ (mulVec_eigenvectorBasis_ofReal hA i)
  split_ifs with hi
  · rw [h.1 hi, one_smul]
  · rw [h.2 hi, zero_smul]

open Classical in
theorem isSpectralProjection_eigDiag (hA : A.IsHermitian) (S : Set ℝ) :
    IsSpectralProjection A S (eigDiag hA fun x => if x ∈ S then 1 else 0) := fun E ψ h => by
  rw [eigDiag_mulVec_of_eigenvector hA _ h]
  exact ⟨fun hE => by simp [hE], fun hE => by simp [hE]⟩

theorem IsSpectralProjection.isStarProjection {P : Matrix ι ι ℂ} {S : Set ℝ} (hA : A.IsHermitian) (hP : IsSpectralProjection A S P) :
    IsStarProjection P := by
  classical
  rw [hP.eq_eigDiag hA]
  constructor
  · change _ * _ = _
    rw [eigDiag_mul]; congr 1; funext x; split_ifs <;> simp
  · change (_)ᴴ = _
    rw [eigDiag_conjTranspose]; congr 1; funext x; split_ifs <;> simp

/-- The statement of `existsUnique_isSpectralProjection` (line 528). -/
theorem existsUnique_isSpectralProjection_aux (hA : A.IsHermitian) (S : Set ℝ) :
    ∃! P : Matrix ι ι ℂ, IsSpectralProjection A S P ∧ P.IsHermitian ∧ P * P = P := by
  classical
  have h := isSpectralProjection_eigDiag hA S
  have h' := h.isStarProjection hA
  exact ⟨_, ⟨h, h'.isSelfAdjoint, h'.isIdempotentElem⟩, fun Q hQ => hQ.1.eq_eigDiag hA⟩

/-- If every eigenvalue in `S` has modulus at most `c`, then `‖A P‖ ≤ c`. -/
theorem IsSpectralProjection.norm_mul_le {P : Matrix ι ι ℂ} {S : Set ℝ} (hA : A.IsHermitian) (hP : IsSpectralProjection A S P) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ S, |x| ≤ c) : ‖A * P‖ ≤ c := by
  classical
  have h1 : A * P = eigDiag hA fun x => (x : ℂ) * if x ∈ S then 1 else 0 := by
    rw [← eigDiag_mul, eigDiag_id, ← hP.eq_eigDiag hA]
  rw [h1]
  refine norm_eigDiag_le hA _ hc fun i => ?_
  split_ifs with hi
  · rw [mul_one, Complex.norm_real]; exact h _ hi
  · simpa using hc

open Classical in
/-- The trace of a spectral projection counts the eigenvalues in `S`, with multiplicity. -/
theorem IsSpectralProjection.trace_eq {P : Matrix ι ι ℂ} {S : Set ℝ} (hA : A.IsHermitian) (hP : IsSpectralProjection A S P) :
    P.trace = ((A.charpoly.roots.countP fun z => z.re ∈ S : ℕ) : ℂ) := by
  rw [hP.eq_eigDiag hA, trace_eigDiag, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Finset.sum_boole]
  rfl

/-- The trace of a projection is its rank. -/
theorem trace_eq_rank {B : Matrix ι ι ℂ} (hB : IsStarProjection B) : B.trace = (B.rank : ℂ) := by
  have h1 : IsIdempotentElem (toEuclideanLin B) := by
    change toEuclideanLin B ∘ₗ toEuclideanLin B = _
    rw [← toLpLin_mul_same]; exact congrArg _ hB.isIdempotentElem
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h1)
  rw [Matrix.rank_eq_finrank_range_toLin B (EuclideanSpace.basisFun ι ℂ).toBasis (EuclideanSpace.basisFun ι ℂ).toBasis,
    ← toEuclideanLin_eq_toLin_orthonormal, ← h2, toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- Projections of equal rank: `‖P - Q‖ = ‖(1 - Q) P‖`, lines 549-551. -/
theorem norm_sub_eq_of_trace_eq {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : P.trace = Q.trace) :
    ‖P - Q‖ = ‖(1 - Q) * P‖ := by
  let Φ := toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hn : ∀ B : Matrix ι ι ℂ, ‖Φ B‖ = ‖B‖ := l2_opNorm_toEuclideanCLM
  have hs : ∀ {B : Matrix ι ι ℂ}, IsStarProjection B → IsStarProjection (Φ B) := fun hB => hB.map Φ
  have htr : ∀ {B : Matrix ι ι ℂ}, IsStarProjection B → B.trace = (Module.finrank ℂ (LinearMap.range (toEuclideanLin B)) : ℂ) := fun {B} hB => by
    rw [trace_eq_rank hB, toEuclideanLin_eq_toLin_orthonormal,
      Matrix.rank_eq_finrank_range_toLin B (EuclideanSpace.basisFun ι ℂ).toBasis (EuclideanSpace.basisFun ι ℂ).toBasis]
  obtain ⟨i1, e1⟩ := _root_.isStarProjection_iff_eq_starProjection_range.1 (hs hP)
  obtain ⟨i2, e2⟩ := _root_.isStarProjection_iff_eq_starProjection_range.1 (hs hQ)
  have hr : Module.finrank ℂ (Φ P).range = Module.finrank ℂ (Φ Q).range := by
    have := (htr hP).symm.trans (h.trans (htr hQ))
    exact_mod_cast this
  have key := Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hr
  rw [Submodule.projectionGap_def, Submodule.directedProjectionGap_def, Submodule.starProjection_orthogonal', ← e1, ← e2] at key
  rw [← hn, ← hn, map_sub, map_mul, map_sub, map_one]
  exact key

end SpinCorrelations

end
