module

public import SpinCorrelations.Lib.Matrix.FormDet

/-! The adjugate of `z - K(v,t)`: one entry in the basis `p_1, q_1, …, p_D, q_D`, where `K` is tridiagonal, and its norm at an eigenvalue
(lines 830-847). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem adjugate_of_unitary {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) : adjugate W = W.det • star W := by
  calc adjugate W = adjugate W * (W * star W) := by rw [mem_unitaryGroup_iff.1 hW, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The adjugate in another orthonormal basis. -/
theorem adjugate_conj {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    adjugate (star W * X * W) = star W * adjugate X * W := by
  have hW' : star W ∈ unitaryGroup ι ℂ := Unitary.star_mem hW
  have h1 : (star W).det * W.det = 1 := by rw [← det_mul, mem_unitaryGroup_iff'.1 hW, det_one]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_unitary hW, adjugate_of_unitary hW', star_star, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, smul_smul, mul_comm, h1, one_smul, Matrix.mul_assoc]

/-- Lines 838-840: at an eigenvalue `λ_i` of a Hermitian matrix, `adj(λ_i - A) = ∏_{j ≠ i} (λ_i - λ_j) P_i`, eigenvalues with multiplicity, `P_i` the
projection onto the eigenspace; both sides vanish if `λ_i` is a multiple eigenvalue. Hence `‖adj(λ_i - A)‖ = ∏_{j ≠ i} |λ_i - λ_j|`. -/
theorem adjugate_sub_eigenvalue {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    (∀ P, IsSpectralProjection A {hA.eigenvalues i} P →
      adjugate ((hA.eigenvalues i : ℂ) • 1 - A) = ((∏ j ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues j) : ℝ) : ℂ) • P) ∧
      ‖adjugate ((hA.eigenvalues i : ℂ) • 1 - A)‖ = ∏ j ∈ Finset.univ.erase i, |hA.eigenvalues i - hA.eigenvalues j| := by
  classical
  have key : ∀ P, IsSpectralProjection A {hA.eigenvalues i} P →
      adjugate ((hA.eigenvalues i : ℂ) • 1 - A) = ((∏ j ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues j) : ℝ) : ℂ) • P := by
    intro P hP
    set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
    have hUm : star U ∈ unitaryGroup ι ℂ := Unitary.star_mem hA.eigenvectorUnitary.2
    have h1 : U * star U = 1 := mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
    have h2 : (hA.eigenvalues i : ℂ) • 1 - A = star (star U) * diagonal (fun j => ((hA.eigenvalues i - hA.eigenvalues j : ℝ) : ℂ)) * star U := by
      have h3 : A = U * diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * star U := (eigDiag_id hA).symm
      have h4 : (diagonal fun j => ((hA.eigenvalues i - hA.eigenvalues j : ℝ) : ℂ)) =
          (hA.eigenvalues i : ℂ) • (1 : Matrix ι ι ℂ) - diagonal fun j => ((hA.eigenvalues j : ℝ) : ℂ) := by
        rw [smul_one_eq_diagonal, diagonal_sub]; simp only [Complex.ofReal_sub]
      rw [h4, star_star, Matrix.mul_sub, Matrix.sub_mul, ← h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]
    rw [h2, adjugate_conj hUm, star_star, adjugate_diagonal, hP.eq_eigDiag hA, eigDiag, ← hU, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    rw [← diagonal_smul]
    congr 1
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_singleton_iff]
    rw [← Complex.ofReal_prod]
    by_cases hk : k = i
    · rw [hk, ite_eq_left rfl, mul_one]
    · have h5 : ∏ j ∈ Finset.univ.erase k, (hA.eigenvalues i - hA.eigenvalues j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hk, Finset.mem_univ i⟩) (sub_self _)
      rw [h5, Complex.ofReal_zero]
      split_ifs with h6
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by rw [h6, sub_self]), Complex.ofReal_zero, zero_mul]
      · rw [mul_zero]
  refine ⟨key, ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, IsSpectralProjection A {hA.eigenvalues i} P := ⟨_, isSpectralProjection_eigDiag hA {hA.eigenvalues i}⟩
  have h1 : ‖P‖ = 1 := by
    refine le_antisymm (hP.isStarProjection hA).norm_le ?_
    have h2 := vnorm_mulVec_le P ⇑(hA.eigenvectorBasis i)
    have h3 : vnorm ⇑(hA.eigenvectorBasis i) = 1 := vnorm_of_unit ((braket_eigenvectorBasis hA i i).trans (ite_eq_left rfl))
    rwa [(hP _ _ (mulVec_eigenvectorBasis_ofReal hA i)).1 rfl, h3, mul_one] at h2
  rw [key P hP, norm_smul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]

/-- The symmetric tridiagonal matrix with zero diagonal and off-diagonal entries `c_0, c_1, …`. -/
def tridiag (c : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b =>
  if (a : ℕ) = b + 1 then c b else if (b : ℕ) = a + 1 then c a else 0

/-- The entry `(1,n+1)` of `adj(z - B)` for tridiagonal `B`: the last row and the first column are deleted. -/
theorem norm_adjugate_tridiag (c : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖adjugate (z • 1 - tridiag c (n + 1)) 0 (Fin.last n)‖ = ∏ a ∈ Finset.range n, ‖c a‖ := by
  rw [adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, det_of_isLowerTriangular]
  · rw [norm_prod, ← Fin.prod_univ_eq_prod_range fun a => ‖c a‖]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a.castSucc a.succ = 0 := Matrix.one_apply_ne (by simp [Fin.ext_iff])
    have h2 : ¬((a : ℕ) = a + 1 + 1) := by omega
    simp [tridiag, h1, h2]
  · intro a b hab
    have hab' : (a : ℕ) < b := Fin.lt_def.1 (OrderDual.toDual_lt_toDual.1 hab)
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a.castSucc b.succ = 0 := Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)
    have h2 : ¬((a : ℕ) = b + 1 + 1) := by omega
    have h3 : ¬((b : ℕ) = a) := by omega
    simp [tridiag, h1, h2, h3]

end general

variable {m : ℕ}

/-- The basis `p_1, q_1, …, p_D, q_D` in this order, numbered from `0`. -/
noncomputable def pqSeq (m a : ℕ) : SignVec m → ℂ := if a % 2 = 0 then pVec m (a / 2 + 1) else qVec m (a / 2 + 1)

/-- The successive off-diagonal entries `d_1, t, d_2, …, t, d_D`, numbered from `0`. -/
noncomputable def pqOff (v : Fin m → ℝ) (t : ℝ) (a : ℕ) : ℂ := if a % 2 = 0 then (signDot (signSeq m (a / 2 + 1)) v : ℂ) else (t : ℂ)

theorem braket_pqSeq (hm : 1 ≤ m) {a b : ℕ} (ha : a < 2 * 2 ^ (m - 1)) (hb : b < 2 * 2 ^ (m - 1)) :
    braket (pqSeq m a) (pqSeq m b) = if a = b then 1 else 0 := by
  have ha' : a / 2 + 1 ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨by omega, by omega⟩
  have hb' : b / 2 + 1 ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨by omega, by omega⟩
  have e : ∀ (c d : ℂ) (p r : Prop) [Decidable p] [Decidable r], (p ↔ r) → (if p then c else d) = if r then c else d := by
    intro c d p r _ _ h; simp only [h]
  unfold pqSeq
  by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0
  · rw [ite_eq_left h1, ite_eq_left h2, braket_pVec_pVec hm ha' hb']; exact e _ _ _ _ (by omega)
  · rw [ite_eq_left h1, ite_eq_right h2, braket_pVec_qVec hm ha' hb']; exact (ite_eq_right (by omega)).symm
  · rw [ite_eq_right h1, ite_eq_left h2, braket_qVec_pVec hm ha' hb']; exact (ite_eq_right (by omega)).symm
  · rw [ite_eq_right h1, ite_eq_right h2, braket_qVec_qVec hm ha' hb']; exact e _ _ _ _ (by omega)

/-- Lines 830-833: in the order `p_1, q_1, …, p_D, q_D` the matrix of `K(v,t)` is tridiagonal, with zero diagonal and off-diagonal entries
`d_1, t, d_2, …, t, d_D`. -/
theorem opK_tridiagonal (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) {a b : ℕ} (ha : a < 2 * 2 ^ (m - 1)) (hb : b < 2 * 2 ^ (m - 1)) :
    braket (pqSeq m a) (opK v t *ᵥ pqSeq m b) = if a = b + 1 then pqOff v t b else if b = a + 1 then pqOff v t a else 0 := by
  -- the image of a basis vector: the next one and the previous one
  have key : opK v t *ᵥ pqSeq m b = (if b + 1 < 2 * 2 ^ (m - 1) then pqOff v t b • pqSeq m (b + 1) else 0) +
      if 1 ≤ b then pqOff v t (b - 1) • pqSeq m (b - 1) else 0 := by
    rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
    · have e1 : pqSeq m (2 * j) = pVec m (j + 1) := by unfold pqSeq; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
      have e2 : pqSeq m (2 * j + 1) = qVec m (j + 1) := by unfold pqSeq; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
      have e3 : pqOff v t (2 * j) = (signDot (signSeq m (j + 1)) v : ℂ) := by unfold pqOff; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
      rw [opK, add_mulVec, smul_mulVec, e1, e2, e3, diagonal_mulVec_pVec, ite_eq_left (by omega)]
      congr 1
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [opV_mulVec_pVec_one hm, smul_zero, ite_eq_right (by omega)]
      · rw [opV_mulVec_pVec hm hj (by omega), ite_eq_left (by omega)]
        unfold pqOff pqSeq
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * j - 1) / 2 + 1 = j by omega]
    · have e1 : pqSeq m (2 * j + 1) = qVec m (j + 1) := by unfold pqSeq; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
      have e2 : pqSeq m (2 * j + 1 + 1) = pVec m (j + 1 + 1) := by unfold pqSeq; rw [ite_eq_left (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      have e3 : pqOff v t (2 * j + 1) = (t : ℂ) := by unfold pqOff; rw [ite_eq_right (by omega)]
      have e4 : pqOff v t (2 * j + 1 - 1) • pqSeq m (2 * j + 1 - 1) = (signDot (signSeq m (j + 1)) v : ℂ) • pVec m (j + 1) := by
        unfold pqOff pqSeq
        rw [ite_eq_left (by omega), ite_eq_left (by omega), show (2 * j + 1 - 1) / 2 = j by omega]
      rw [opK, add_mulVec, smul_mulVec, e1, e2, e3, diagonal_mulVec_qVec, add_comm, ite_eq_left (show 1 ≤ 2 * j + 1 by omega), e4]
      congr 1
      by_cases hj : j + 1 < 2 ^ (m - 1)
      · rw [opV_mulVec_qVec hm (by omega) hj, ite_eq_left (by omega)]
      · rw [show j + 1 = 2 ^ (m - 1) by omega, opV_mulVec_qVec_last hm, smul_zero, ite_eq_right (by omega)]
  rw [key, braket_add_right]
  have h1 : braket (pqSeq m a) (if b + 1 < 2 * 2 ^ (m - 1) then pqOff v t b • pqSeq m (b + 1) else 0) = if a = b + 1 then pqOff v t b else 0 := by
    split_ifs with h2 h3 h3
    · rw [braket_smul_right, braket_pqSeq hm ha h2, ite_eq_left h3, mul_one]
    · rw [braket_smul_right, braket_pqSeq hm ha h2, ite_eq_right h3, mul_zero]
    · omega
    · simp [braket]
  have h2 : braket (pqSeq m a) (if 1 ≤ b then pqOff v t (b - 1) • pqSeq m (b - 1) else 0) = if b = a + 1 then pqOff v t a else 0 := by
    split_ifs with h2 h3 h3
    · rw [braket_smul_right, braket_pqSeq hm ha (by omega), ite_eq_left (by omega), mul_one, show b - 1 = a by omega]
    · rw [braket_smul_right, braket_pqSeq hm ha (by omega), ite_eq_right (by omega), mul_zero]
    · omega
    · simp [braket]
  rw [h1, h2]
  split_ifs with h3 h4 h4
  · omega
  · rw [add_zero]
  · rw [zero_add]
  · rw [zero_add]

theorem prod_range_two_mul_add_one {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ a ∈ Finset.range (2 * N + 1), f a = (∏ j ∈ Finset.range (N + 1), f (2 * j)) * ∏ j ∈ Finset.range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ (fun j => f (2 * j)) (N + 1), Finset.prod_range_succ (fun j => f (2 * j + 1)) N, mul_assoc, mul_comm (f (2 * N + 1))]
    exact mul_mul_mul_comm _ _ _ _

/-- Lines 833-837: for every complex `z`, the entry of `adj(z - K)` between the first and the last vector of this basis has modulus
`t^{D-1} ∏_j |d_j| = t^{D-1} F(v)`; the minor is triangular (`norm_adjugate_tridiag`). -/
theorem norm_adjugate_opK (hm : 1 ≤ m) (v : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    ‖braket (pVec m 1) (adjugate (z • 1 - opK v t) *ᵥ qVec m (2 ^ (m - 1)))‖ = t ^ (2 ^ (m - 1) - 1) * formProduct v := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (m - 1) = N + 1 := ⟨2 ^ (m - 1) - 1, by omega⟩
  have hcard : Fintype.card (SignVec m) = 2 * N + 1 + 1 := by rw [card_pq hm, Fintype.card_sum, Fintype.card_fin, hN]; ring
  let e : SignVec m ≃ Fin (2 * N + 1 + 1) := Fintype.equivFinOfCardEq hcard
  have hlt : ∀ a : Fin (2 * N + 1 + 1), (a : ℕ) < 2 * 2 ^ (m - 1) := fun a => by have := a.2; omega
  let W : Matrix (SignVec m) (SignVec m) ℂ := Matrix.of fun s s' => pqSeq m (e s') s
  have hent : ∀ (X : Matrix (SignVec m) (SignVec m) ℂ) (s s' : SignVec m), (star W * X * W) s s' = braket (pqSeq m (e s)) (X *ᵥ pqSeq m (e s')) := by
    intro X s s'
    rw [Matrix.mul_assoc]
    rfl
  have hW : W ∈ unitaryGroup (SignVec m) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext s s'
    have h1 := hent 1 s s'
    rw [Matrix.mul_one, one_mulVec, braket_pqSeq hm (hlt _) (hlt _)] at h1
    refine h1.trans (Eq.trans ?_ (Matrix.one_apply (i := s) (j := s')).symm)
    by_cases h : s = s'
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (e.injective (Fin.ext h'))]
  have h1 : star W * (z • 1 - opK v t) * W = (z • 1 - tridiag (pqOff v t) (2 * N + 1 + 1)).submatrix e e := by
    have h2 : star W * opK v t * W = (tridiag (pqOff v t) (2 * N + 1 + 1)).submatrix e e := by
      ext s s'
      rw [hent, opK_tridiagonal hm v t (hlt _) (hlt _)]; rfl
    rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mem_unitaryGroup_iff'.1 hW]
    ext s s'
    have h4 : (1 : Matrix (SignVec m) (SignVec m) ℂ) s s' = (1 : Matrix (Fin (2 * N + 1 + 1)) (Fin (2 * N + 1 + 1)) ℂ) (e s) (e s') :=
      (congrFun (congrFun (submatrix_one_equiv e) s) s').symm
    rw [Matrix.sub_apply, Matrix.smul_apply, h4]
    rfl
  have h2 := adjugate_conj hW (z • 1 - opK v t)
  rw [h1, adjugate_submatrix_equiv_self] at h2
  have h3 := congrFun (congrFun h2 (e.symm 0)) (e.symm (Fin.last (2 * N + 1)))
  rw [hent, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply] at h3
  have e1 : pqSeq m ((0 : Fin (2 * N + 1 + 1)) : ℕ) = pVec m 1 := by unfold pqSeq; simp
  have e2 : pqSeq m ((Fin.last (2 * N + 1) : Fin (2 * N + 1 + 1)) : ℕ) = qVec m (2 ^ (m - 1)) := by
    unfold pqSeq
    rw [Fin.val_last, ite_eq_right (by omega), show (2 * N + 1) / 2 + 1 = 2 ^ (m - 1) by omega]
  rw [e1, e2] at h3
  rw [← h3, norm_adjugate_tridiag, prod_range_two_mul_add_one, mul_comm, formProduct_eq_prod_fin,
    Fin.prod_univ_eq_prod_range fun j => |signDot (signSeq m (j + 1)) v|, hN]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => t) fun j _ => ?_]
    · simp
    · unfold pqOff; rw [ite_eq_right (by omega), Complex.norm_real, Real.norm_of_nonneg ht]
  · refine Finset.prod_congr rfl fun j _ => ?_
    unfold pqOff
    rw [ite_eq_left (by omega), Complex.norm_real, Real.norm_eq_abs, show 2 * j / 2 = j by omega]

/-- The entry of lines 830-837 is at most the norm of the adjugate. -/
theorem formProduct_le_norm_adjugate (hm : 1 ≤ m) (v : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    t ^ (2 ^ (m - 1) - 1) * formProduct v ≤ ‖adjugate (z • 1 - opK v t)‖ := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  rw [← norm_adjugate_opK hm v ht z]
  generalize adjugate (z • 1 - opK v t) = X
  have hp : vnorm (pVec m 1) = 1 := vnorm_of_unit ((braket_pVec_pVec hm ⟨le_rfl, hD⟩ ⟨le_rfl, hD⟩).trans (ite_eq_left rfl))
  have hq : vnorm (qVec m (2 ^ (m - 1))) = 1 := vnorm_of_unit ((braket_qVec_qVec hm ⟨hD, le_rfl⟩ ⟨hD, le_rfl⟩).trans (ite_eq_left rfl))
  have h1 := norm_braket_le (pVec m 1) (X *ᵥ qVec m (2 ^ (m - 1)))
  have h2 := vnorm_mulVec_le X (qVec m (2 ^ (m - 1)))
  rw [hp, one_mul] at h1
  rw [hq, mul_one] at h2
  exact h1.trans h2

/-- For a closest pair `λ_i, λ_j` of a Hermitian matrix: `‖adj(λ_i - A)‖ ≤ (2‖A‖)^{N-2} gap(A)`, `N` the dimension. -/
theorem exists_norm_adjugate_le_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hc : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ |hA.eigenvalues i - hA.eigenvalues j| = gap A ∧
      ‖adjugate ((hA.eigenvalues i : ℂ) • 1 - A)‖ ≤ (2 * ‖A‖) ^ (Fintype.card ι - 2) * gap A := by
  have hne : Nonempty {p : ι × ι // p.1 ≠ p.2} := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hc
    exact ⟨⟨(a, b), hab⟩⟩
  obtain ⟨p, h1⟩ := exists_eq_ciInf_of_finite (f := fun p : {p : ι × ι // p.1 ≠ p.2} => |hA.eigenvalues p.1.1 - hA.eigenvalues p.1.2|)
  rw [← gap_eq_iInf_aux hA] at h1
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij : i ≠ j := hij
  have h1 : |hA.eigenvalues i - hA.eigenvalues j| = gap A := h1
  refine ⟨i, j, hij, h1, ?_⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [(adjugate_sub_eigenvalue hA i).2, ← Finset.prod_erase_mul _ _ hj, h1]
  refine mul_le_mul_of_nonneg_right ?_ (h1 ▸ abs_nonneg _)
  have h2 : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  rw [← h2]
  refine prod_le_pow_card_real (fun k _ => abs_nonneg _) fun k _ => ?_
  have h3 := abs_sub (hA.eigenvalues i) (hA.eigenvalues k)
  have h4 := abs_eigenvalues_le_norm hA i
  have h5 := abs_eigenvalues_le_norm hA k
  linarith

/-- Lines 840-845: with `λ` in a closest pair, `t^{D-1}F(v) ≤ ‖adj(λ-K)‖ = ∏_{μ ≠ λ} |λ-μ| ≤ (2‖K‖)^{2D-2} gap(K)`: one of the `2D-1` factors is
the gap, the others are at most `2‖K‖`. No simplicity is needed. -/
theorem formProduct_le_gap (hm : 1 ≤ m) (v : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ i j, i ≠ j ∧ |(opK_isHermitian v t).eigenvalues i - (opK_isHermitian v t).eigenvalues j| = gap (opK v t) ∧
      t ^ (2 ^ (m - 1) - 1) * formProduct v ≤ ‖adjugate (((opK_isHermitian v t).eigenvalues i : ℂ) • 1 - opK v t)‖ ∧
      ‖adjugate (((opK_isHermitian v t).eigenvalues i : ℂ) • 1 - opK v t)‖ ≤ (2 * ‖opK v t‖) ^ (2 * 2 ^ (m - 1) - 2) * gap (opK v t)) ∧
      t ^ (2 ^ (m - 1) - 1) * formProduct v ≤ (2 * ‖opK v t‖) ^ (2 * 2 ^ (m - 1) - 2) * gap (opK v t) := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hcard : Fintype.card (SignVec m) = 2 * 2 ^ (m - 1) := by rw [card_pq hm, Fintype.card_sum, Fintype.card_fin]; ring
  obtain ⟨i, j, hij, h1, h2⟩ := exists_norm_adjugate_le_gap (opK_isHermitian v t) (by omega)
  rw [hcard] at h2
  have h3 := formProduct_le_norm_adjugate hm v ht ((opK_isHermitian v t).eigenvalues i : ℂ)
  exact ⟨⟨i, j, hij, h1, h3, h2⟩, h3.trans h2⟩

/-- Lines 846-847: if `K` has a multiple eigenvalue, the adjugate vanishes there, so `F(v) = 0` for `t > 0`, and the inequality of lines 838-847 still holds. -/
theorem formProduct_eq_zero_of_multiple (hm : 1 ≤ m) (v : Fin m → ℝ) {t : ℝ} (ht : 0 < t) {i j : SignVec m} (hij : i ≠ j)
    (h : (opK_isHermitian v t).eigenvalues i = (opK_isHermitian v t).eigenvalues j) :
    adjugate (((opK_isHermitian v t).eigenvalues i : ℂ) • 1 - opK v t) = 0 ∧ formProduct v = 0 ∧
      t ^ (2 ^ (m - 1) - 1) * formProduct v ≤ (2 * ‖opK v t‖) ^ (2 * 2 ^ (m - 1) - 2) * gap (opK v t) := by
  have h1 : adjugate (((opK_isHermitian v t).eigenvalues i : ℂ) • 1 - opK v t) = 0 := by
    rw [← norm_eq_zero, (adjugate_sub_eigenvalue (opK_isHermitian v t) i).2]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩) (by rw [h, sub_self, abs_zero])
  refine ⟨h1, ?_, (formProduct_le_gap hm v ht.le).2⟩
  have h2 := norm_adjugate_opK hm v ht.le ((opK_isHermitian v t).eigenvalues i : ℂ)
  rw [h1, zero_mulVec, show braket (pVec m 1) (0 : SignVec m → ℂ) = 0 by simp [braket], norm_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ ht.ne')

end SpinCorrelations

end
