module

public import SpinCorrelations.Lib.Matrix.Signs
public import SpinCorrelations.Definitions

/-! The basis `p_1, …, p_D, q_1, …, q_D` and the operators `V`, `P_0`, `K` in it (lines 485-512). All statements hold for every `m ≥ 1`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Inner products and rank-one operators -/

section general
variable {ι : Type*} [Fintype ι]

theorem braket_add_right (φ ψ χ : ι → ℂ) : braket φ (ψ + χ) = braket φ ψ + braket φ χ := dotProduct_add _ _ _
theorem braket_sub_right (φ ψ χ : ι → ℂ) : braket φ (ψ - χ) = braket φ ψ - braket φ χ := dotProduct_sub _ _ _
theorem braket_smul_right (φ ψ : ι → ℂ) (c : ℂ) : braket φ (c • ψ) = c * braket φ ψ := dotProduct_smul _ _ _
theorem braket_add_left (φ ψ χ : ι → ℂ) : braket (φ + ψ) χ = braket φ χ + braket ψ χ := by
  simp only [braket, star_add, add_dotProduct]
theorem braket_sub_left (φ ψ χ : ι → ℂ) : braket (φ - ψ) χ = braket φ χ - braket ψ χ := by
  simp only [braket, star_sub, sub_dotProduct]
theorem braket_smul_left (φ ψ : ι → ℂ) (c : ℂ) : braket (c • φ) ψ = star c * braket φ ψ := by
  simp only [braket, star_smul, smul_dotProduct, smul_eq_mul]
theorem star_braket (φ ψ : ι → ℂ) : star (braket φ ψ) = braket ψ φ := by
  unfold braket
  rw [star_dotProduct, star_star, dotProduct_comm]

theorem ketbra_mulVec (φ ψ χ : ι → ℂ) : ketbra φ ψ *ᵥ χ = braket ψ χ • φ := by
  ext i
  simp only [ketbra, vecMulVec_mulVec, braket, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]

theorem ketbra_conjTranspose {ι : Type*} (φ ψ : ι → ℂ) : (ketbra φ ψ)ᴴ = ketbra ψ φ := by
  ext i j
  simp [ketbra, vecMulVec_apply, mul_comm]

theorem ketbra_transpose_of_real {ι : Type*} {φ ψ : ι → ℂ} (hφ : star φ = φ) (hψ : star ψ = ψ) :
    (ketbra φ ψ)ᵀ = ketbra ψ φ := by
  ext i j
  simp [ketbra, vecMulVec_apply, mul_comm, hφ, hψ]

theorem ketbra_mul_ketbra (a b c d : ι → ℂ) : ketbra a b * ketbra c d = braket b c • ketbra a d := by
  simp only [ketbra, vecMulVec_mul_vecMulVec, braket]
  ext i j; simp [vecMulVec_apply, mul_assoc, mul_comm]

theorem braket_ket [DecidableEq ι] (a b : ι) : braket (ket a) (ket b) = if a = b then 1 else 0 := by
  simp only [braket, ket, ← Pi.single_star, star_one, single_dotProduct, one_mul, Pi.single_apply]

end general

/-! ### The basis -/

variable {m : ℕ}

theorem mem_Icc_succ {D : ℕ} (i : Fin D) : (i : ℕ) + 1 ∈ Set.Icc 1 D := ⟨by omega, i.2⟩

theorem sqrt_two_inv_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem star_sqrt_two_inv : star ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by simp

theorem braket_pVec_pVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (pVec m i) (pVec m j) = if i = j then 1 else 0 := by
  have e : (fun k => !signSeq m i k) = (fun k => !signSeq m j k) ↔ i = j := by
    rw [← signSeq_inj hm hi hj]
    exact ⟨fun h => funext fun k => Bool.not_inj (congrFun h k), fun h => by rw [h]⟩
  simp only [pVec, braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_ket, star_sqrt_two_inv,
    signSeq_inj hm hi hj, e, signSeq_ne_not hm hi hj, (signSeq_ne_not hm hj hi).symm, ite_false]
  rw [← mul_add, ← mul_assoc, sqrt_two_inv_mul]
  split_ifs <;> norm_num

theorem braket_qVec_qVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (qVec m i) (qVec m j) = if i = j then 1 else 0 := by
  have e : (fun k => !signSeq m i k) = (fun k => !signSeq m j k) ↔ i = j := by
    rw [← signSeq_inj hm hi hj]
    exact ⟨fun h => funext fun k => Bool.not_inj (congrFun h k), fun h => by rw [h]⟩
  simp only [qVec, braket_smul_left, braket_smul_right, braket_sub_left, braket_sub_right, braket_ket, star_sqrt_two_inv,
    signSeq_inj hm hi hj, e, signSeq_ne_not hm hi hj, (signSeq_ne_not hm hj hi).symm, ite_false]
  rw [← mul_sub, ← mul_assoc, sqrt_two_inv_mul]
  split_ifs <;> norm_num

theorem braket_pVec_qVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (pVec m i) (qVec m j) = 0 := by
  have e : (fun k => !signSeq m i k) = (fun k => !signSeq m j k) ↔ i = j := by
    rw [← signSeq_inj hm hi hj]
    exact ⟨fun h => funext fun k => Bool.not_inj (congrFun h k), fun h => by rw [h]⟩
  simp only [pVec, qVec, braket_smul_left, braket_smul_right, braket_add_left, braket_sub_right, braket_ket, star_sqrt_two_inv,
    signSeq_inj hm hi hj, e, signSeq_ne_not hm hi hj, (signSeq_ne_not hm hj hi).symm, ite_false]
  split_ifs <;> norm_num

theorem braket_qVec_pVec (hm : 1 ≤ m) {i j : ℕ} (hi : i ∈ Set.Icc 1 (2 ^ (m - 1))) (hj : j ∈ Set.Icc 1 (2 ^ (m - 1))) :
    braket (qVec m i) (pVec m j) = 0 := by
  rw [← star_braket, braket_pVec_qVec hm hj hi, star_zero]

/-- The change of basis: its columns are `p_1, …, p_D, q_1, …, q_D`. -/
noncomputable def pqMat (m : ℕ) : Matrix (SignVec m) (Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1))) ℂ :=
  Matrix.of fun s => Sum.elim (fun j => pVec m (j + 1) s) (fun j => qVec m (j + 1) s)

theorem pqMat_mulVec_inl (j : Fin (2 ^ (m - 1))) : pqMat m *ᵥ Pi.single (Sum.inl j) 1 = pVec m (j + 1) := by
  rw [mulVec_single_one]; rfl

theorem pqMat_mulVec_inr (j : Fin (2 ^ (m - 1))) : pqMat m *ᵥ Pi.single (Sum.inr j) 1 = qVec m (j + 1) := by
  rw [mulVec_single_one]; rfl

theorem pqMat_conjTranspose_mul (hm : 1 ≤ m) : (pqMat m)ᴴ * pqMat m = 1 := by
  ext a b
  have h : ((pqMat m)ᴴ * pqMat m) a b = braket (fun s => pqMat m s a) (fun s => pqMat m s b) := rfl
  refine h.trans (Eq.trans ?_ (Matrix.one_apply (i := a) (j := b)).symm)
  rcases a with a | a <;> rcases b with b | b
  · exact (braket_pVec_pVec hm (mem_Icc_succ a) (mem_Icc_succ b)).trans (by simp [Fin.ext_iff])
  · exact (braket_pVec_qVec hm (mem_Icc_succ a) (mem_Icc_succ b)).trans (by simp)
  · exact (braket_qVec_pVec hm (mem_Icc_succ a) (mem_Icc_succ b)).trans (by simp)
  · exact (braket_qVec_qVec hm (mem_Icc_succ a) (mem_Icc_succ b)).trans (by simp [Fin.ext_iff])

theorem card_pq (hm : 1 ≤ m) : Fintype.card (SignVec m) = Fintype.card (Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [pow_succ, mul_two]

theorem pqMat_mul_conjTranspose (hm : 1 ≤ m) : pqMat m * (pqMat m)ᴴ = 1 :=
  (mul_eq_one_comm_of_card_eq _ _ _ (card_pq hm).symm).1 (pqMat_conjTranspose_mul hm)

/-- Completeness: `∑_j (|p_j⟩⟨p_j| + |q_j⟩⟨q_j|) = 1`. -/
theorem sum_ketbra_pq (hm : 1 ≤ m) :
    ∑ j : Fin (2 ^ (m - 1)), (ketbra (pVec m (j + 1)) (pVec m (j + 1)) + ketbra (qVec m (j + 1)) (qVec m (j + 1))) = 1 := by
  rw [← pqMat_mul_conjTranspose hm]
  ext a b
  refine (Matrix.sum_apply a b _ _).trans ?_
  refine Eq.trans ?_ (Matrix.mul_apply (M := pqMat m) (N := (pqMat m)ᴴ)).symm
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- Lines 485-496: `p_1, …, p_D, q_1, …, q_D` is an orthonormal basis of `ℂ^{2^m}`: the inner products, and completeness. -/
theorem pq_orthonormal_basis (hm : 1 ≤ m) :
    (∀ i ∈ Set.Icc 1 (2 ^ (m - 1)), ∀ j ∈ Set.Icc 1 (2 ^ (m - 1)),
      braket (pVec m i) (pVec m j) = (if i = j then 1 else 0) ∧ braket (qVec m i) (qVec m j) = (if i = j then 1 else 0) ∧
        braket (pVec m i) (qVec m j) = 0 ∧ braket (qVec m i) (pVec m j) = 0) ∧
      ∑ j : Fin (2 ^ (m - 1)), (ketbra (pVec m (j + 1)) (pVec m (j + 1)) + ketbra (qVec m (j + 1)) (qVec m (j + 1))) = 1 :=
  ⟨fun _ hi _ hj => ⟨braket_pVec_pVec hm hi hj, braket_qVec_qVec hm hi hj, braket_pVec_qVec hm hi hj, braket_qVec_pVec hm hi hj⟩,
    sum_ketbra_pq hm⟩

/-- Two operators that agree on all `p_j`, `q_j` are equal. -/
theorem ext_pq (hm : 1 ≤ m) {A B : Matrix (SignVec m) (SignVec m) ℂ}
    (hp : ∀ j ∈ Set.Icc 1 (2 ^ (m - 1)), A *ᵥ pVec m j = B *ᵥ pVec m j)
    (hq : ∀ j ∈ Set.Icc 1 (2 ^ (m - 1)), A *ᵥ qVec m j = B *ᵥ qVec m j) : A = B := by
  have h : A * pqMat m = B * pqMat m := by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases a with a | a
    · rw [pqMat_mulVec_inl]; exact hp _ (mem_Icc_succ a)
    · rw [pqMat_mulVec_inr]; exact hq _ (mem_Icc_succ a)
  calc A = A * pqMat m * (pqMat m)ᴴ := by rw [Matrix.mul_assoc, pqMat_mul_conjTranspose hm, Matrix.mul_one]
    _ = B := by rw [h, Matrix.mul_assoc, pqMat_mul_conjTranspose hm, Matrix.mul_one]

/-! ### `V` and `P_0` -/

theorem opV_mulVec (χ : SignVec m → ℂ) :
    opV m *ᵥ χ = ∑ j ∈ Finset.Ico 1 (2 ^ (m - 1)), (braket (qVec m j) χ • pVec m (j + 1) + braket (pVec m (j + 1)) χ • qVec m j) := by
  unfold opV
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.add_mulVec, ketbra_mulVec, ketbra_mulVec]

/-- `V q_j = p_{j+1}` for `1 ≤ j < D`, lines 492-498. -/
theorem opV_mulVec_qVec (hm : 1 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < 2 ^ (m - 1)) : opV m *ᵥ qVec m j = pVec m (j + 1) := by
  rw [opV_mulVec, Finset.sum_eq_single j]
  · rw [braket_qVec_qVec hm ⟨h1, h2.le⟩ ⟨h1, h2.le⟩, braket_pVec_qVec hm ⟨by omega, h2⟩ ⟨h1, h2.le⟩]; simp
  · intro b hb hbj
    have := Finset.mem_Ico.1 hb
    rw [braket_qVec_qVec hm ⟨this.1, this.2.le⟩ ⟨h1, h2.le⟩, braket_pVec_qVec hm ⟨by omega, this.2⟩ ⟨h1, h2.le⟩]; simp [hbj]
  · exact fun h => (h (Finset.mem_Ico.2 ⟨h1, h2⟩)).elim

/-- `V p_{j+1} = q_j` for `1 ≤ j < D`, lines 492-498. -/
theorem opV_mulVec_pVec (hm : 1 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < 2 ^ (m - 1)) : opV m *ᵥ pVec m (j + 1) = qVec m j := by
  rw [opV_mulVec, Finset.sum_eq_single j]
  · rw [braket_qVec_pVec hm ⟨h1, h2.le⟩ ⟨by omega, h2⟩, braket_pVec_pVec hm ⟨by omega, h2⟩ ⟨by omega, h2⟩]; simp
  · intro b hb hbj
    have := Finset.mem_Ico.1 hb
    rw [braket_qVec_pVec hm ⟨this.1, this.2.le⟩ ⟨by omega, h2⟩, braket_pVec_pVec hm ⟨by omega, this.2⟩ ⟨by omega, h2⟩]; simp [hbj]
  · exact fun h => (h (Finset.mem_Ico.2 ⟨h1, h2⟩)).elim

/-- `V p_1 = 0`, lines 497-498. -/
theorem opV_mulVec_pVec_one (hm : 1 ≤ m) : opV m *ᵥ pVec m 1 = 0 := by
  rw [opV_mulVec]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := Finset.mem_Ico.1 hb
  rw [braket_qVec_pVec hm ⟨this.1, this.2.le⟩ ⟨le_rfl, by omega⟩, braket_pVec_pVec hm ⟨by omega, this.2⟩ ⟨le_rfl, by omega⟩]
  have h : b ≠ 0 := by omega
  simp [h]

/-- `V q_D = 0`, lines 497-498. -/
theorem opV_mulVec_qVec_last (hm : 1 ≤ m) : opV m *ᵥ qVec m (2 ^ (m - 1)) = 0 := by
  rw [opV_mulVec]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := Finset.mem_Ico.1 hb
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  rw [braket_qVec_qVec hm ⟨this.1, this.2.le⟩ ⟨hD, le_rfl⟩, braket_pVec_qVec hm ⟨by omega, this.2⟩ ⟨hD, le_rfl⟩]
  simp [this.2.ne]

theorem projP0_mulVec (χ : SignVec m → ℂ) :
    projP0 m *ᵥ χ = braket (pVec m 1) χ • pVec m 1 + braket (qVec m (2 ^ (m - 1))) χ • qVec m (2 ^ (m - 1)) := by
  unfold projP0
  rw [Matrix.add_mulVec, ketbra_mulVec, ketbra_mulVec]

/-- `V² = 1 - P_0`, line 548. -/
theorem opV_mul_opV (hm : 1 ≤ m) : opV m * opV m = 1 - projP0 m := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  refine ext_pq hm (fun j hj => ?_) fun j hj => ?_
  · rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, projP0_mulVec, braket_pVec_pVec hm ⟨le_rfl, hD⟩ hj,
      braket_qVec_pVec hm ⟨hD, le_rfl⟩ hj]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [zero_add, opV_mulVec_pVec_one hm]; simp
    · rw [opV_mulVec_pVec hm hi hj.2, opV_mulVec_qVec hm hi hj.2]
      simp [hi.ne']
  · rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, projP0_mulVec, braket_pVec_qVec hm ⟨le_rfl, hD⟩ hj,
      braket_qVec_qVec hm ⟨hD, le_rfl⟩ hj]
    rcases hj.2.eq_or_lt with rfl | h
    · rw [opV_mulVec_qVec_last hm]; simp
    · rw [opV_mulVec_qVec hm hj.1 h, opV_mulVec_pVec hm hj.1 h]; simp [h.ne']

theorem star_pVec (j : ℕ) : star (pVec m j) = pVec m j := by
  simp only [pVec, star_smul, star_add, ket, ← Pi.single_star, star_one, star_sqrt_two_inv]

theorem star_qVec (j : ℕ) : star (qVec m j) = qVec m j := by
  simp only [qVec, star_smul, star_sub, ket, ← Pi.single_star, star_one, star_sqrt_two_inv]

theorem opV_isHermitian (m : ℕ) : (opV m).IsHermitian := by
  unfold opV Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_add, ketbra_conjTranspose, ketbra_conjTranspose, add_comm]

theorem opV_transpose (m : ℕ) : (opV m)ᵀ = opV m := by
  unfold opV
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_add, ketbra_transpose_of_real (star_pVec _) (star_qVec _), ketbra_transpose_of_real (star_qVec _) (star_pVec _), add_comm]

/-- `V` is real symmetric, lines 492-493. -/
theorem opV_isRealSymm (m : ℕ) : IsRealSymm (opV m) := by
  refine ⟨opV_transpose m, fun i j => ?_⟩
  have h := congrFun₂ (opV_isHermitian m) j i
  have h' := congrFun₂ (opV_transpose m) j i
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.transpose_apply] at h'
  rw [← h'] at h
  exact Complex.conj_eq_iff_im.1 h

/-- `P_0` is an orthogonal projection (line 512), for every `m ≥ 1`. -/
theorem projP0_isProjection_aux (hm : 1 ≤ m) : (projP0 m).IsHermitian ∧ projP0 m * projP0 m = projP0 m := by
  have hD : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  constructor
  · unfold projP0 Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, ketbra_conjTranspose, ketbra_conjTranspose]
  · have hpp := braket_pVec_pVec (m := m) hm (i := 1) (j := 1) ⟨le_rfl, hD⟩ ⟨le_rfl, hD⟩
    have hqq := braket_qVec_qVec (m := m) hm ⟨hD, le_rfl⟩ ⟨hD, le_rfl⟩
    have hpq := braket_pVec_qVec (m := m) hm ⟨le_rfl, hD⟩ ⟨hD, le_rfl⟩
    have hqp := braket_qVec_pVec (m := m) hm ⟨hD, le_rfl⟩ ⟨le_rfl, hD⟩
    unfold projP0
    rw [mul_add, add_mul, add_mul, ketbra_mul_ketbra, ketbra_mul_ketbra, ketbra_mul_ketbra, ketbra_mul_ketbra, hpp, hqq, hpq, hqp]
    simp

/-- `‖V‖ ≤ 1` for every `m ≥ 1`. -/
theorem norm_opV_le (hm : 1 ≤ m) : ‖opV m‖ ≤ 1 := by
  have hP := projP0_isProjection_aux hm
  have h1 : ‖(1 : Matrix (SignVec m) (SignVec m) ℂ) - projP0 m‖ ≤ 1 := by
    have : IsStarProjection (1 - projP0 m) := IsStarProjection.one_sub ⟨hP.2, hP.1⟩
    exact this.norm_le
  have h2 : ‖opV m‖ * ‖opV m‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, opV_isHermitian m, opV_mul_opV hm]; exact h1
  nlinarith [norm_nonneg (opV m)]

/-- Lines 492-498: `V` is real symmetric, exchanges `q_j` and `p_{j+1}` for `1 ≤ j < D`, kills `p_1`, `q_D`, and `‖V‖ = 1`
(for `m ≥ 2`; at `m = 1` the sum is empty). -/
theorem opV_properties (hm : 2 ≤ m) :
    IsRealSymm (opV m) ∧
      (∀ j, 1 ≤ j → j < 2 ^ (m - 1) → opV m *ᵥ qVec m j = pVec m (j + 1) ∧ opV m *ᵥ pVec m (j + 1) = qVec m j) ∧
      opV m *ᵥ pVec m 1 = 0 ∧ opV m *ᵥ qVec m (2 ^ (m - 1)) = 0 ∧ ‖opV m‖ = 1 := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨opV_isRealSymm m, fun j h1 h2 => ⟨opV_mulVec_qVec hm1 h1 h2, opV_mulVec_pVec hm1 h1 h2⟩, opV_mulVec_pVec_one hm1,
    opV_mulVec_qVec_last hm1, le_antisymm (norm_opV_le hm1) ?_⟩
  have h2 : 1 < 2 ^ (m - 1) := Nat.one_lt_two_pow (by omega)
  by_contra hlt
  have h3 : opV m *ᵥ (opV m *ᵥ qVec m 1) = qVec m 1 := by
    rw [opV_mulVec_qVec hm1 le_rfl h2, opV_mulVec_pVec hm1 le_rfl h2]
  have h4 := Matrix.l2_opNorm_mulVec (opV m) (WithLp.toLp 2 (opV m *ᵥ qVec m 1))
  have h5 := Matrix.l2_opNorm_mulVec (opV m) (WithLp.toLp 2 (qVec m 1))
  simp only [h3] at h4 h5
  have h6 : 0 < ‖(WithLp.toLp 2 (qVec m 1) : EuclideanSpace ℂ (SignVec m))‖ := by
    rw [norm_pos_iff]
    intro h0
    have h7 := braket_qVec_qVec (m := m) hm1 (i := 1) (j := 1) ⟨le_rfl, h2.le⟩ ⟨le_rfl, h2.le⟩
    rw [show qVec m 1 = 0 from (WithLp.toLp_eq_zero 2).1 h0] at h7
    simp [braket] at h7
  have h8 := norm_nonneg (opV m)
  nlinarith [mul_le_mul_of_nonneg_left h5 h8, mul_pos h6 (by linarith : 0 < 1 - ‖opV m‖)]

end SpinCorrelations

end
