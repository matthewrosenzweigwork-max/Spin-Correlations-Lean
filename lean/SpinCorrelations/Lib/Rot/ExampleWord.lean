module

public import SpinCorrelations.Lib.Matrix.CentralCov
public import SpinCorrelations.Lib.Matrix.LevelPair
public import SpinCorrelations.Lib.Matrix.Signs
public import SpinCorrelations.Lib.Chain.Example
public import SpinCorrelations.Lib.Prob.FieldEvent

/-! The two letters `x_i`, `y_i` on the central doublet of one word (lines 1220-1246). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

theorem signSeq_eq_true (hm : 3 ≤ m) {j : ℕ} (hj : j = 1 ∨ j = 2 ^ (m - 1)) {i : Fin m} (hi : (i : ℕ) ≠ 1) : signSeq m j i = true := by
  obtain ⟨h1, h2⟩ := signSeq_first_last_aux (m := m) (by omega)
  rcases hj with rfl | rfl
  · rw [h1]; rfl
  · rw [h2]; simp [signLast, hi]

/-- A diagonal operator with values `c`, `-c` at `s^j`, `-s^j` exchanges `p_j` and `q_j`, up to the factor `c`. -/
theorem diagonal_mulVec_pq {d : SignVec m → ℂ} {j : ℕ} {c : ℂ} (h1 : d (signSeq m j) = c) (h2 : d (fun i => !signSeq m j i) = -c) :
    diagonal d *ᵥ pVec m j = c • qVec m j ∧ diagonal d *ᵥ qVec m j = c • pVec m j := by
  unfold pVec qVec
  constructor
  · rw [mulVec_smul, mulVec_add, diagonal_mulVec_ket, diagonal_mulVec_ket, h1, h2]; module
  · rw [mulVec_smul, mulVec_sub, diagonal_mulVec_ket, diagonal_mulVec_ket, h1, h2]; module

theorem letterZ_five_pq (hm : 3 ≤ m) {j : ℕ} (hj : j = 1 ∨ j = 2 ^ (m - 1)) :
    letterZ m 5 *ᵥ pVec m j = qVec m j ∧ letterZ m 5 *ᵥ qVec m j = pVec m j := by
  have h := signSeq_eq_true hm hj (i := ⟨0, by omega⟩) (by simp)
  have h1 := diagonal_mulVec_pq (d := fun s : SignVec m => ((spin (s ⟨0, by omega⟩) : ℤ) : ℂ)) (j := j) (c := 1)
    (by simp only [h]; simp [spin]) (by simp only [h]; simp [spin])
  rw [one_smul, one_smul] at h1
  rw [letterZ_five (by omega)]
  exact h1

theorem letterZ_last_pq (hm : 3 ≤ m) {j : ℕ} (hj : j = 1 ∨ j = 2 ^ (m - 1)) :
    letterZ m (4 * m + 2) *ᵥ pVec m j = -qVec m j ∧ letterZ m (4 * m + 2) *ᵥ qVec m j = -pVec m j := by
  have h := signSeq_eq_true hm hj (i := ⟨m - 1, by omega⟩) (by simp only; omega)
  have h1 := diagonal_mulVec_pq (d := fun s : SignVec m => ((spin (s ⟨m - 1, by omega⟩) : ℤ) : ℂ)) (j := j) (c := 1)
    (by simp only [h]; simp [spin]) (by simp only [h]; simp [spin])
  rw [one_smul, one_smul] at h1
  rw [letterZ_last (by omega), neg_mulVec, neg_mulVec, h1.1, h1.2]
  exact ⟨rfl, rfl⟩

/-- Lines 1220-1225: the sites `x_i`, `y_i` carry the letters `s_1`, `-s_m`, and `P₀Z_{x_i}P₀ = P₀Z_{y_i}P₀ = 0`, `Z_{x_i}Z_{y_i}P₀ = -P₀`, since
`s^1` and `s^D` have first and last coordinate one. -/
theorem projP0_letters (hm : 3 ≤ m) :
    ((letterZ m 5 = diagonal fun s : SignVec m => ((spin (s ⟨0, by omega⟩) : ℤ) : ℂ)) ∧
      letterZ m (4 * m + 2) = -diagonal fun s : SignVec m => ((spin (s ⟨m - 1, by omega⟩) : ℤ) : ℂ)) ∧
    projP0 m * letterZ m 5 * projP0 m = 0 ∧ projP0 m * letterZ m (4 * m + 2) * projP0 m = 0 ∧
      letterZ m 5 * letterZ m (4 * m + 2) * projP0 m = -projP0 m := by
  have hm1 : 1 ≤ m := by omega
  have hD : 2 ≤ 2 ^ (m - 1) := by calc 2 = 2 ^ 1 := rfl
                                   _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have i1 : 1 ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨le_rfl, by omega⟩
  have iD : 2 ^ (m - 1) ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨by omega, le_rfl⟩
  have b1 : braket (pVec m 1) (qVec m 1) = 0 := braket_pVec_qVec hm1 i1 i1
  have b2 : braket (qVec m (2 ^ (m - 1))) (qVec m 1) = 0 := (braket_qVec_qVec hm1 iD i1).trans (ite_eq_right (by omega))
  have b3 : braket (pVec m 1) (pVec m (2 ^ (m - 1))) = 0 := (braket_pVec_pVec hm1 i1 iD).trans (ite_eq_right (by omega))
  have b4 : braket (qVec m (2 ^ (m - 1))) (pVec m (2 ^ (m - 1))) = 0 := braket_qVec_pVec hm1 iD iD
  obtain ⟨x1, x1'⟩ := letterZ_five_pq hm (Or.inl rfl)
  obtain ⟨xD, xD'⟩ := letterZ_five_pq hm (Or.inr rfl)
  obtain ⟨y1, -⟩ := letterZ_last_pq hm (Or.inl rfl)
  obtain ⟨-, yD⟩ := letterZ_last_pq hm (Or.inr rfl)
  refine ⟨⟨letterZ_five hm1, letterZ_last hm1⟩, ?_, ?_, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, projP0_mulVec (Pi.single a 1), mulVec_add, mulVec_smul, mulVec_smul, x1, xD', projP0_mulVec, zero_mulVec]
    simp only [braket_add_right, braket_smul_right, b1, b2, b3, b4, mul_zero, add_zero, zero_smul]
  · refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, projP0_mulVec (Pi.single a 1), mulVec_add, mulVec_smul, mulVec_smul, y1, yD, ← neg_one_smul ℂ (qVec m 1),
      ← neg_one_smul ℂ (pVec m (2 ^ (m - 1))), projP0_mulVec, zero_mulVec]
    simp only [braket_add_right, braket_smul_right, b1, b2, b3, b4, mul_zero, add_zero, zero_smul]
  · refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec, projP0_mulVec (Pi.single a 1), mulVec_add, mulVec_smul, mulVec_smul, y1, yD, mulVec_add, mulVec_smul, mulVec_smul,
      mulVec_neg, mulVec_neg, x1', xD, smul_neg, smul_neg, neg_add]

theorem letterZ_isHermitian (m o : ℕ) : (letterZ m o).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp [Pi.star_apply])

theorem norm_letterZ_le (m o : ℕ) : ‖letterZ m o‖ ≤ 1 := by
  rw [letterZ, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro s
  cases letter m (signFun s) o <;> simp [spin]

/-- The central level `s_min(M)` of `K(v,t)` has a unit eigenvector. -/
theorem exists_central_eigenvector (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ∃ φ : SignVec m → ℂ, braket φ φ = 1 ∧ opK v t *ᵥ φ = ((sMin (matM v t) : ℝ) : ℂ) • φ := by
  have hK := opK_isHermitian v t
  have h1 : ((sMin (matM v t) : ℝ) : ℂ) ∈ (opK v t).charpoly.roots := by
    rw [roots_charpoly_opK_central hm]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (Or.inl (by simp)))
  rw [hK.roots_charpoly_eq_eigenvalues] at h1
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  have hi' : hK.eigenvalues i = sMin (matM v t) := Complex.ofReal_injective hi
  exact ⟨_, (braket_eigenvectorBasis hK i i).trans (ite_eq_left rfl), by rw [← hi']; exact mulVec_eigenvectorBasis_ofReal hK i⟩

/-- Lines 1226-1246 for the letters: on the field event with `0 < q < 1/8` there is a unit eigenvector of `K(v,t)` with
`Cov(Z_{x_i}, Z_{y_i}) ≤ -1 + 24q²`. -/
theorem exists_eigenvector_cov_letters (hm : 3 ≤ m) {v : Fin m → ℝ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq8 : q < 1 / 8)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    ∃ (φ : SignVec m → ℂ) (E : ℝ), braket φ φ = 1 ∧ opK v t *ᵥ φ = (E : ℂ) • φ ∧
      (cov φ (letterZ m 5) (letterZ m (4 * m + 2))).re ≤ -1 + 24 * q ^ 2 := by
  obtain ⟨φ, h1, h2⟩ := exists_central_eigenvector (by omega) v t
  obtain ⟨-, a1, a2, a3⟩ := projP0_letters hm
  have h3 := (central_eigenvector_close (by omega) ht hq hq8 hd h1 (Or.inl rfl) h2).1
  refine ⟨φ, _, h1, h2, (cov_le_of_close (isStarProjection_projP0 (by omega)) h1 (norm_letterZ_le m 5) (norm_letterZ_le m _) (letterZ_isHermitian m 5)
    (letterZ_isHermitian m _) ?_ a1 a2 a3 h3).2.2.2.1⟩
  unfold letterZ
  rw [diagonal_mul_diagonal]
  exact isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp [Pi.star_apply])

end SpinCorrelations

end
