module

public import SpinCorrelations.Lib.Matrix.VecNorm
public import SpinCorrelations.Lib.Matrix.LevelPair

/-! The operator `G₀ = K(v_L,t_L) ⊗ 1 + 1 ⊗ K(v_R,t_R)` and its four central levels (lines 1351-1372). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

section general
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem norm_kronecker_one_le (A : Matrix α α ℂ) : ‖A ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖A‖ := by
  let Φ : Matrix α α ℂ →⋆ₐ[ℂ] Matrix (α × β) (α × β) ℂ :=
    { toFun := fun A => A ⊗ₖ (1 : Matrix β β ℂ)
      map_one' := one_kronecker_one
      map_mul' := fun A B => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun A B => add_kronecker _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
      map_star' := fun A => by rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le Φ A

theorem norm_one_kronecker_le (B : Matrix β β ℂ) : ‖(1 : Matrix α α ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  let Φ : Matrix β β ℂ →⋆ₐ[ℂ] Matrix (α × β) (α × β) ℂ :=
    { toFun := fun B => (1 : Matrix α α ℂ) ⊗ₖ B
      map_one' := one_kronecker_one
      map_mul' := fun A B => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun A B => kronecker_add _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
      map_star' := fun A => by rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le Φ B

/-- `‖A ⊗ B‖ ≤ ‖A‖ ‖B‖`. -/
theorem norm_kronecker_le (A : Matrix α α ℂ) (B : Matrix β β ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) := by rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_kronecker_one_le A) (norm_one_kronecker_le B) (norm_nonneg _) (norm_nonneg _))

omit [DecidableEq α] [DecidableEq β] in
theorem isStarProjection_kronecker {P : Matrix α α ℂ} {Q : Matrix β β ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (P ⊗ₖ Q) := by
  constructor
  · change _ * _ = _
    rw [← mul_kronecker_mul, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
  · change star _ = _
    have h1 : Pᴴ = P := hP.isSelfAdjoint
    have h2 : Qᴴ = Q := hQ.isSelfAdjoint
    rw [star_eq_conjTranspose, conjTranspose_kronecker, h1, h2]

/-- The product of the two eigenbases. -/
noncomputable def prodUnitary {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : Matrix (α × β) (α × β) ℂ :=
  (hA.eigenvectorUnitary : Matrix α α ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix β β ℂ)

theorem prodUnitary_mem {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    prodUnitary hA hB ∈ unitaryGroup (α × β) ℂ := kronecker_mem_unitary hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2

theorem eigDiag_kronecker {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℂ) :
    eigDiag hA f ⊗ₖ eigDiag hB g =
      prodUnitary hA hB * diagonal (fun p : α × β => f (hA.eigenvalues p.1) * g (hB.eigenvalues p.2)) * star (prodUnitary hA hB) := by
  unfold eigDiag prodUnitary
  rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal, star_eq_conjTranspose, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_kronecker]

theorem eigDiag_one {A : Matrix α α ℂ} (hA : A.IsHermitian) : eigDiag hA (fun _ => 1) = 1 :=
  ext_eigenvectorBasis hA fun i => by rw [eigDiag_mulVec_eigenvectorBasis, one_smul, one_mulVec]

theorem kronecker_sum_eq_diagonal {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B =
      prodUnitary hA hB * diagonal (fun p : α × β => ((hA.eigenvalues p.1 + hB.eigenvalues p.2 : ℝ) : ℂ)) * star (prodUnitary hA hB) := by
  have h1 := eigDiag_kronecker hA hB (fun x => (x : ℂ)) fun _ => 1
  have h2 := eigDiag_kronecker hA hB (fun _ => 1) fun x => (x : ℂ)
  rw [eigDiag_id, eigDiag_one] at h1 h2
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  simp only [mul_one, one_mul, Complex.ofReal_add]

end general

variable {m : ℕ}

/-- `G₀`, line 1348. -/
noncomputable def opG₀ (vL : Fin m → ℝ) (tL : ℝ) (vR : Fin m → ℝ) (tR : ℝ) : Matrix (SignVec m × SignVec m) (SignVec m × SignVec m) ℂ :=
  opK vL tL ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ) + (1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ opK vR tR

theorem opG₀_isHermitian (vL : Fin m → ℝ) (tL : ℝ) (vR : Fin m → ℝ) (tR : ℝ) : (opG₀ vL tL vR tR).IsHermitian := by
  unfold opG₀
  rw [IsHermitian, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, (opK_isHermitian vL tL).eq,
    (opK_isHermitian vR tR).eq]

/-- The central levels of `K(v,t)`. -/
noncomputable def centralSet (v : Fin m → ℝ) (t : ℝ) : Set ℝ := {sMin (matM v t), -sMin (matM v t)}

/-- The hypothesis of Lemma 2.1, `|s^j·v| ≤ q t`; on the event (2.17) it holds for both words (lines 695-701). -/
def SmallFields (v : Fin m → ℝ) (t q : ℝ) : Prop := ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t

/-- Every eigenvalue of `K(v,t)` is central, or within `q t` of `t` or of `-t`; the central ones are at most `t q^D`. -/
theorem level_cases (hm : 1 ≤ m) {v : Fin m → ℝ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hd : SmallFields v t q) (i : SignVec m) :
    ((opK_isHermitian v t).eigenvalues i ∈ centralSet v t ∧ |(opK_isHermitian v t).eigenvalues i| ≤ t * q ^ (2 ^ (m - 1))) ∨
      ((opK_isHermitian v t).eigenvalues i ∉ centralSet v t ∧ (1 - q) * t ≤ |(opK_isHermitian v t).eigenvalues i| ∧
        |(opK_isHermitian v t).eigenvalues i| ≤ (1 + q) * t) := by
  set x := (opK_isHermitian v t).eigenvalues i with hx
  by_cases h : x ∈ centralSet v t
  · refine Or.inl ⟨h, le_trans ?_ (sMin_le_mul_pow v ht hd)⟩
    rcases h with h | h
    · rw [h, abs_of_nonneg (sMin_nonneg v t)]
    · rw [Set.mem_singleton_iff.1 h, abs_neg, abs_of_nonneg (sMin_nonneg v t)]
  · refine Or.inr ⟨h, ?_⟩
    have h1 : (x : ℂ) ∈ (opK v t).charpoly.roots := by
      rw [(opK_isHermitian v t).roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
    rw [roots_charpoly_opK_central hm] at h1
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h1
    obtain rfl : y = x := Complex.ofReal_injective hxy
    have h2 : ∃ E ∈ upperLevels v t, |x| = |E| := by
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact absurd (by simpa [centralSet] using hy) h
      · rcases Multiset.mem_add.1 hy with hy | hy
        · exact ⟨x, hy, rfl⟩
        · obtain ⟨E, hE, hE'⟩ := Multiset.mem_map.1 hy
          exact ⟨E, hE, by rw [← hE', abs_neg]⟩
    obtain ⟨E, hE, hE'⟩ := h2
    have h3 := abs_le.1 (abs_sub_le_of_mem_upperLevels ht hq hd hE)
    rw [hE']
    exact ⟨le_trans (by linarith) (le_abs_self E), abs_le.2 ⟨by nlinarith, by linarith⟩⟩

/-- The premises on the two words in Section 4.1: (2.17) for both, and `t_L ∈ [3T/4, T]`, `t_R ∈ [T/4, 3T/8]` from (4.6). -/
structure TwoWordData (m : ℕ) (vL : Fin m → ℝ) (tL : ℝ) (vR : Fin m → ℝ) (tR T q : ℝ) (PL PR : Matrix (SignVec m) (SignVec m) ℂ) : Prop where
  hm : 1 ≤ m
  hT : 0 < T
  hq : 0 < q
  hq' : q ≤ 1 / 512
  hL : 3 / 4 * T ≤ tL ∧ tL ≤ T
  hR : 1 / 4 * T ≤ tR ∧ tR ≤ 3 / 8 * T
  fL : SmallFields vL tL q
  fR : SmallFields vR tR q
  pL : IsSpectralProjection (opK vL tL) (centralSet vL tL) PL
  pR : IsSpectralProjection (opK vR tR) (centralSet vR tR) PR

namespace TwoWordData

variable {vL vR : Fin m → ℝ} {tL tR T q : ℝ} {PL PR : Matrix (SignVec m) (SignVec m) ℂ}

/-- The projections of the doublet lemma exist for both words. -/
theorem exists_data (hm : 1 ≤ m) (hT : 0 < T) (hq : 0 < q) (hq' : q ≤ 1 / 512) (hL : 3 / 4 * T ≤ tL ∧ tL ≤ T) (hR : 1 / 4 * T ≤ tR ∧ tR ≤ 3 / 8 * T)
    (fL : SmallFields vL tL q) (fR : SmallFields vR tR q) : ∃ PL PR, TwoWordData m vL tL vR tR T q PL PR :=
  ⟨_, _, hm, hT, hq, hq', hL, hR, fL, fR, isSpectralProjection_eigDiag (opK_isHermitian vL tL) _, isSpectralProjection_eigDiag (opK_isHermitian vR tR) _⟩

variable (h : TwoWordData m vL tL vR tR T q PL PR)
include h

theorem tL_pos : 0 < tL := by linarith [h.hL.1, h.hT]
theorem tR_pos : 0 < tR := by linarith [h.hR.1, h.hT]
theorem isProjL : IsStarProjection PL := h.pL.isStarProjection (opK_isHermitian vL tL)
theorem isProjR : IsStarProjection PR := h.pR.isStarProjection (opK_isHermitian vR tR)
theorem isProj : IsStarProjection (PL ⊗ₖ PR) := isStarProjection_kronecker h.isProjL h.isProjR

theorem pow_le : q ^ (2 ^ (m - 1)) ≤ q := pow_le_of_le_one h.hq.le (by linarith [h.hq']) (by positivity)

/-- Lines 1351-1363, (4.9): with `P = P_L ⊗ P_R`, `P_* = P₀ ⊗ P₀`,
`‖P - P_*‖ ≤ ‖(P_L - P₀) ⊗ P_R‖ + ‖P₀ ⊗ (P_R - P₀)‖ ≤ 4q` and `‖G₀P‖ ≤ ‖K(v_L,t_L)P_L‖ + ‖K(v_R,t_R)P_R‖ ≤ (t_L+t_R)q^D ≤ 2Tq^D`. -/
theorem norm_sub_and_norm_mul_le :
    (‖PL ⊗ₖ PR - projP0 m ⊗ₖ projP0 m‖ ≤ ‖(PL - projP0 m) ⊗ₖ PR‖ + ‖projP0 m ⊗ₖ (PR - projP0 m)‖ ∧
      ‖(PL - projP0 m) ⊗ₖ PR‖ + ‖projP0 m ⊗ₖ (PR - projP0 m)‖ ≤ 4 * q) ∧
    ‖opG₀ vL tL vR tR * (PL ⊗ₖ PR)‖ ≤ ‖opK vL tL * PL‖ + ‖opK vR tR * PR‖ ∧
    ‖opK vL tL * PL‖ + ‖opK vR tR * PR‖ ≤ (tL + tR) * q ^ (2 ^ (m - 1)) ∧
    (tL + tR) * q ^ (2 ^ (m - 1)) ≤ 2 * T * q ^ (2 ^ (m - 1)) := by
  have hq4 : q < 1 / 4 := by linarith [h.hq']
  have hL := norm_sub_projP0_le (v := vL) h.hm h.tL_pos h.hq hq4 h.fL h.pL
  have hR := norm_sub_projP0_le (v := vR) h.hm h.tR_pos h.hq hq4 h.fR h.pR
  have hL' : ‖PL - projP0 m‖ ≤ 2 * q := hL.1.le.trans (hL.2.1.le.trans (hL.2.2.1.trans (hL.2.2.2.1.trans hL.2.2.2.2)))
  have hR' : ‖PR - projP0 m‖ ≤ 2 * q := hR.1.le.trans (hR.2.1.le.trans (hR.2.2.1.trans (hR.2.2.2.1.trans hR.2.2.2.2)))
  have nL := h.isProjL.norm_le
  have nR := h.isProjR.norm_le
  have n0 := (isStarProjection_projP0 h.hm).norm_le
  have kL := (norm_opK_mul_le (v := vL) h.hm h.tL_pos h.fL h.pL).2.2
  have kR := (norm_opK_mul_le (v := vR) h.hm h.tR_pos h.fR h.pR).2.2
  have hD : 0 ≤ q ^ (2 ^ (m - 1)) := pow_nonneg h.hq.le _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have e : PL ⊗ₖ PR - projP0 m ⊗ₖ projP0 m = (PL - projP0 m) ⊗ₖ PR + projP0 m ⊗ₖ (PR - projP0 m) := by
      ext p r
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
      ring
    rw [e]; exact norm_add_le _ _
  · have h1 := (norm_kronecker_le (PL - projP0 m) PR).trans (mul_le_of_le_one_right (norm_nonneg _) nR)
    have h2 := (norm_kronecker_le (projP0 m) (PR - projP0 m)).trans (mul_le_of_le_one_left (norm_nonneg _) n0)
    linarith
  · have e : opG₀ vL tL vR tR * (PL ⊗ₖ PR) = (opK vL tL * PL) ⊗ₖ PR + PL ⊗ₖ (opK vR tR * PR) := by
      unfold opG₀
      rw [Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_kronecker_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) nR))
      ((norm_kronecker_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) nL)))
  · linarith
  · exact mul_le_mul_of_nonneg_right (by linarith [h.hL.2, h.hR.2, h.hT]) hD

/-- The sums of two levels, at least one of them noncentral, lines 1365-1372. -/
theorem le_abs_level_add (i j : SignVec m) :
    let a := (opK_isHermitian vL tL).eigenvalues i
    let b := (opK_isHermitian vR tR).eigenvalues j
    (a ∉ centralSet vL tL → b ∉ centralSet vR tR → (tL - q * T) - (tR + q * T) ≤ |a + b| ∧ (3 / 8 - 2 * q) * T ≤ (tL - q * T) - (tR + q * T)) ∧
      ((a ∉ centralSet vL tL ∧ b ∈ centralSet vR tR) ∨ (a ∈ centralSet vL tL ∧ b ∉ centralSet vR tR) →
        T / 4 - q * T - T * q ^ (2 ^ (m - 1)) ≤ |a + b|) ∧
      T / 8 ≤ (3 / 8 - 2 * q) * T ∧ T / 8 ≤ T / 4 - q * T - T * q ^ (2 ^ (m - 1)) := by
  intro a b
  have hq := h.hq
  have hq' := h.hq'
  have hT := h.hT
  obtain ⟨hL1, hL2⟩ := h.hL
  obtain ⟨hR1, hR2⟩ := h.hR
  have hD := h.pow_le
  have hD0 : 0 ≤ q ^ (2 ^ (m - 1)) := pow_nonneg hq.le _
  have cL := level_cases h.hm h.tL_pos hq h.fL i
  have cR := level_cases h.hm h.tR_pos hq h.fR j
  have qL : q * tL ≤ q * T := mul_le_mul_of_nonneg_left hL2 hq.le
  have qR : q * tR ≤ q * T := mul_le_mul_of_nonneg_left (by linarith) hq.le
  have dL : tL * q ^ (2 ^ (m - 1)) ≤ T * q ^ (2 ^ (m - 1)) := mul_le_mul_of_nonneg_right hL2 hD0
  have dR : tR * q ^ (2 ^ (m - 1)) ≤ T * q ^ (2 ^ (m - 1)) := mul_le_mul_of_nonneg_right (by linarith) hD0
  have dT : T * q ^ (2 ^ (m - 1)) ≤ q * T := by rw [mul_comm q T]; exact mul_le_mul_of_nonneg_left hD hT.le
  have qT : q * T ≤ T / 512 := by have := mul_le_mul_of_nonneg_right hq' hT.le; linarith
  have t1 : |a| - |b| ≤ |a + b| := by have := abs_sub_abs_le_abs_sub a (-b); rwa [abs_neg, sub_neg_eq_add] at this
  have t2 : |b| - |a| ≤ |a + b| := by have := abs_sub_abs_le_abs_sub b (-a); rwa [abs_neg, sub_neg_eq_add, add_comm b a] at this
  refine ⟨fun ha hb => ?_, fun hab => ?_, by linarith, by linarith⟩
  · obtain ⟨-, a1, -⟩ := cL.resolve_left fun h => ha h.1
    obtain ⟨-, -, b2⟩ := cR.resolve_left fun h => hb h.1
    constructor
    · linarith
    · linarith
  · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨-, a1, -⟩ := cL.resolve_left fun h => ha h.1
      obtain ⟨-, b1⟩ := cR.resolve_right fun h => h.1 hb
      linarith
    · obtain ⟨-, b1, -⟩ := cR.resolve_left fun h => hb h.1
      obtain ⟨-, a1⟩ := cL.resolve_right fun h => h.1 ha
      linarith

/-- Lines 1365-1372: on the orthogonal complement of `ran P` the operator `G₀` is bounded below by `T/8`, so its eigenvalues there have
modulus at least `T/8`. The two cases of the text are `le_abs_level_add`. -/
theorem le_norm_opG₀ : (∀ w, (PL ⊗ₖ PR) *ᵥ w = 0 → T / 8 * vnorm w ≤ vnorm (opG₀ vL tL vR tR *ᵥ w)) ∧
    ∀ (E : ℝ) (w : SignVec m × SignVec m → ℂ), (PL ⊗ₖ PR) *ᵥ w = 0 → w ≠ 0 → opG₀ vL tL vR tR *ᵥ w = (E : ℂ) • w → T / 8 ≤ |E| := by
  classical
  have h1 : ∀ w, (PL ⊗ₖ PR) *ᵥ w = 0 → T / 8 * vnorm w ≤ vnorm (opG₀ vL tL vR tR *ᵥ w) := fun w hw => by
    have hKL := opK_isHermitian vL tL
    have hKR := opK_isHermitian vR tR
    rw [h.pL.eq_eigDiag hKL, h.pR.eq_eigDiag hKR, eigDiag_kronecker] at hw
    unfold opG₀
    rw [kronecker_sum_eq_diagonal hKL hKR]
    refine le_vnorm_mulVec_of_diagonal (prodUnitary_mem hKL hKR) (by linarith [h.hT]) (fun p hp => ?_) hw
    rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨c1, c2, c3, c4⟩ := h.le_abs_level_add p.1 p.2
    by_cases ha : hKL.eigenvalues p.1 ∈ centralSet vL tL <;> by_cases hb : hKR.eigenvalues p.2 ∈ centralSet vR tR
    · simp [ha, hb] at hp
    · exact c4.trans (c2 (Or.inr ⟨ha, hb⟩))
    · exact c4.trans (c2 (Or.inl ⟨ha, hb⟩))
    · exact c3.trans ((c1 ha hb).2.trans (c1 ha hb).1)
  refine ⟨h1, fun E w hw hw0 hE => ?_⟩
  have h2 := h1 w hw
  rw [hE, vnorm_smul, Complex.norm_real, Real.norm_eq_abs] at h2
  exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (vnorm_nonneg w) fun e => hw0 (vnorm_eq_zero e.symm))

end TwoWordData

end SpinCorrelations

end
