module

public import SpinCorrelations.Lib.Chain.RealSymm
public import SpinCorrelations.Lib.Chain.TwoGlue
public import SpinCorrelations.Lib.Matrix.PQBasis
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# The interaction is real symmetric, a contraction and preserves the magnetization (lines 617-628)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker
open scoped Matrix.Norms.L2Operator

theorem braket_prod {α β : Type*} [Fintype α] [Fintype β] (a c : α → ℂ) (b d : β → ℂ) :
    braket (fun p : α × β => a p.1 * b p.2) (fun p => c p.1 * d p.2) = braket a c * braket b d := by
  simp only [braket, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `Ω_m` is a unit vector (lines 610-613). -/
theorem braket_omegaSign {m : ℕ} (hm : 1 ≤ m) : braket (omegaSign m) (omegaSign m) = 1 := by
  have h1 : (1 : ℕ) ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨le_rfl, Nat.one_le_two_pow⟩
  have hD : 2 ^ (m - 1) ∈ Set.Icc 1 (2 ^ (m - 1)) := ⟨Nat.one_le_two_pow, le_rfl⟩
  have e : omegaSign m = ((√2 : ℝ) : ℂ)⁻¹ • ((fun s => pVec m 1 s.1 * pVec m 1 s.2) +
      fun s => qVec m (2 ^ (m - 1)) s.1 * qVec m (2 ^ (m - 1)) s.2) := rfl
  rw [e, braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_add_right, braket_prod,
    braket_prod, braket_prod, braket_prod, braket_pVec_pVec hm h1 h1, braket_qVec_qVec hm hD hD,
    braket_pVec_qVec hm h1 hD, braket_qVec_pVec hm hD h1, star_sqrt_two_inv, ← mul_assoc, sqrt_two_inv_mul]
  norm_num

theorem ketbra_omegaSign_mul_self {m : ℕ} (hm : 1 ≤ m) :
    ketbra (omegaSign m) (omegaSign m) * ketbra (omegaSign m) (omegaSign m) = ketbra (omegaSign m) (omegaSign m) := by
  rw [ketbra_mul_ketbra, braket_omegaSign hm, one_smul]

/-- A bridge between disjoint blocks is an orthogonal projection, hence a contraction. -/
theorem bridgeAt_projection {n m a b : ℕ} (hm : 1 ≤ m) (ha : a + wordLen m ≤ n) (hb : b + wordLen m ≤ n)
    (hab : Disjoint (block n a (wordLen m)) (block n b (wordLen m))) :
    bridgeAt n m a b ha hb * bridgeAt n m a b ha hb = bridgeAt n m a b ha hb ∧ ‖bridgeAt n m a b ha hb‖ ≤ 1 := by
  have hJ : bridgeAt n m a b ha hb * inj (glueTwo n m a b) =
      inj (glueTwo n m a b) * (ketbra (omegaSign m) (omegaSign m) ⊗ₖ 1) := by
    refine mul_inj_eq_kronecker_one (glueTwo_injective ha hb hab) (fun σ s ρ h0 => ?_) fun s s' ρ => ?_
    · obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩, _, _, h3⟩ := bridgeAt_ne_zero h0
      refine ⟨(t, t'), eq_glueTwo ha hb hab ht ht' fun x hx => ?_⟩
      rw [h3 x hx, glueTwo_of_notMem _ hx]
    · refine bridgeAt_apply_word (fun x hx => ?_) (window_glueTwo_left ha _) (window_glueTwo_right hb hab _)
        (window_glueTwo_left ha _) (window_glueTwo_right hb hab _)
      rw [glueTwo_of_notMem _ hx, glueTwo_of_notMem _ hx]
  have hsq : bridgeAt n m a b ha hb * bridgeAt n m a b ha hb = bridgeAt n m a b ha hb := by
    ext σ τ
    by_cases hτ : ∃ p, τ = glueTwo n m a b p
    · obtain ⟨p, rfl⟩ := hτ
      have h1 : bridgeAt n m a b ha hb * bridgeAt n m a b ha hb * inj (glueTwo n m a b) =
          bridgeAt n m a b ha hb * inj (glueTwo n m a b) := by
        rw [Matrix.mul_assoc, hJ, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
          ketbra_omegaSign_mul_self hm]
      have := congrFun (congrFun h1 σ) p
      rwa [mul_inj_apply, mul_inj_apply] at this
    · have h0 : ∀ ρ, bridgeAt n m a b ha hb ρ τ = 0 := by
        intro ρ
        by_contra hc
        obtain ⟨-, -, ⟨t, ht⟩, ⟨t', ht'⟩, -⟩ := bridgeAt_ne_zero hc
        exact hτ ⟨((t, t'), fun x => τ x), eq_glueTwo ha hb hab ht ht' fun x hx => rfl⟩
      rw [Matrix.mul_apply]
      simp [h0]
  refine ⟨hsq, ?_⟩
  have h2 := l2_opNorm_conjTranspose_mul_self (bridgeAt n m a b ha hb)
  rw [(bridgeAt_isRealSymm ha hb).isHermitian.eq, hsq] at h2
  by_contra hc
  nlinarith [not_le.1 hc]

theorem placeAt_self {ℓ : ℕ} (h : 0 + ℓ ≤ ℓ) (A : Op ℓ) : placeAt ℓ 0 h A = A := by
  have hw : ∀ σ : Config ℓ, window 0 h σ = σ := fun σ => funext fun i => congrArg σ (Fin.ext (by simp))
  ext σ τ
  rw [placeAt, ite_eq_left fun x hx => absurd x.2 (by omega), hw, hw]

theorem placeAt_preservesMagnetization {n a ℓ : ℕ} (h : a + ℓ ≤ n) {A : Op ℓ} (hA : PreservesMagnetization A) :
    PreservesMagnetization (placeAt n a h A) := by
  refine preservesMagnetization_iff.2 fun σ τ h0 => ?_
  rw [placeAt] at h0
  split_ifs at h0 with h1
  · rw [magnetization_split h, magnetization_split h, preservesMagnetization_iff.1 hA _ _ h0]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_compl, mem_block] at hx
    rw [h1 x (by omega)]
  · exact absurd rfl h0

theorem diagonal_preservesMagnetization {n : ℕ} (d : Config n → ℂ) : PreservesMagnetization (diagonal d) := by
  change Commute (diagonal d) (totalZ n)
  rw [totalZ_eq_diagonal]
  exact commute_diagonal _ _

theorem norm_pauliZ_le {n : ℕ} (x : Fin n) : ‖pauliZ x‖ ≤ 1 := by
  rw [pauliZ, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro σ
  cases σ x <;> simp [spin]

theorem norm_clW_le (ℓ : ℕ) : ‖clW ℓ‖ ≤ 1 := by
  match ℓ with
  | 0 => simp [clW]
  | 1 => exact norm_pauliZ_le 0
  | 2 =>
    calc ‖pauliZ (0 : Fin 2) * pauliZ 1‖ ≤ ‖pauliZ (0 : Fin 2)‖ * ‖pauliZ (1 : Fin 2)‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_pauliZ_le _) (norm_pauliZ_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  | ℓ + 3 => simp [clW]

namespace WordFamily

variable (F : WordFamily)

theorem wordSum_cases (ℓ : ℕ) : F.wordSum ℓ = 0 ∨ ∃ (j : ℕ) (_ : F.j₀ ≤ j) (h : ℓ = wordLen (F.size j)),
    F.wordSum ℓ = wordAt ℓ (F.size j) 0 (by omega) (opV (F.size j)) := by
  by_cases h : ∃ j, F.j₀ ≤ j ∧ ℓ = wordLen (F.size j)
  · obtain ⟨j, hj, h⟩ := h
    refine Or.inr ⟨j, hj, h, ?_⟩
    rw [F.wordSum_eq hj h, wordTerm, dite_eq_left h]
    rfl
  · exact Or.inl (F.wordSum_eq_zero h)

theorem bridgeSum_cases (ℓ : ℕ) : F.bridgeSum ℓ = 0 ∨
    ∃ (j r : ℕ) (_ : F.j₀ ≤ j) (_ : r ∈ F.dist j) (h : ℓ = wordLen (F.size j) + r),
      F.bridgeSum ℓ = bridgeAt ℓ (F.size j) 0 (0 + r) (by omega) (by omega) := by
  by_cases h : ∃ j r, F.j₀ ≤ j ∧ r ∈ F.dist j ∧ ℓ = wordLen (F.size j) + r
  · obtain ⟨j, r, hj, hr, h⟩ := h
    refine Or.inr ⟨j, r, hj, hr, h, ?_⟩
    rw [F.bridgeSum_eq hj hr h, ← placeAt_bridgeTerm hr h (by omega), placeAt_self]
  · exact Or.inl (F.bridgeSum_eq_zero h)

/-- Lines 618-620 (orthogonality): if both rules apply at the length `ℓ`, then a word on the whole interval contains no
word on either of its ends, so the two operators have product zero. -/
theorem wordSum_mul_bridgeSum (ℓ : ℕ) : F.wordSum ℓ * F.bridgeSum ℓ = 0 := by
  rcases F.wordSum_cases ℓ with h | ⟨i, hi, hl, h⟩
  · rw [h, Matrix.zero_mul]
  rcases F.bridgeSum_cases ℓ with h' | ⟨j, r, hj, hr, hl', h'⟩
  · rw [h', Matrix.mul_zero]
  rw [h, h']
  ext σ τ
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  by_contra hc
  have h1 := (wordAt_ne_zero (left_ne_zero_of_mul hc)).2.1
  have h2 := (bridgeAt_ne_zero (right_ne_zero_of_mul hc)).1
  have h3 := F.dist_ge hj hr
  have h4 := F.wordLen_size_ge hj
  have h5 := (h1.unique h2 (Finset.not_disjoint_iff.2 ⟨⟨0, by omega⟩, by rw [mem_block]; simp only; omega,
    by rw [mem_block]; simp only; omega⟩)).1
  rw [h5] at hl
  omega

theorem norm_wordSum_le (ℓ : ℕ) : ‖F.wordSum ℓ‖ ≤ 1 := by
  rcases F.wordSum_cases ℓ with h | ⟨j, hj, hl, h⟩
  · rw [h, norm_zero]; exact zero_le_one
  · rw [h]; exact (norm_wordAt_le _).trans (norm_opV_le (by have := F.size_ge j hj; omega))

theorem norm_bridgeSum_le (ℓ : ℕ) : ‖F.bridgeSum ℓ‖ ≤ 1 := by
  rcases F.bridgeSum_cases ℓ with h | ⟨j, r, hj, hr, hl, h⟩
  · rw [h, norm_zero]; exact zero_le_one
  · rw [h]
    exact (bridgeAt_projection (by have := F.size_ge j hj; omega) _ _
      (block_disjoint_of_le (by have := F.dist_ge hj hr; omega))).2

theorem wordSum_isRealSymm (ℓ : ℕ) : IsRealSymm (F.wordSum ℓ) := by
  rcases F.wordSum_cases ℓ with h | ⟨j, hj, hl, h⟩
  · rw [h]; exact .zero
  · rw [h]; exact placeAt_isRealSymm _ (wordOp_isRealSymm (opV_isRealSymm _))

theorem bridgeSum_isRealSymm (ℓ : ℕ) : IsRealSymm (F.bridgeSum ℓ) := by
  rcases F.bridgeSum_cases ℓ with h | ⟨j, r, hj, hr, hl, h⟩
  · rw [h]; exact .zero
  · rw [h]; exact bridgeAt_isRealSymm _ _

/-- Lines 618-620, for every word family with bridge weights in `[0,1]`: the sum of the two rules is a contraction. -/
theorem norm_toW_le (hF : F.BridgeLeOne) (ℓ : ℕ) : ‖F.toW ℓ‖ ≤ 1 := by
  rw [toW_eq]
  by_cases h : ℓ < 3
  · have h1 : F.wordSum ℓ = 0 := F.wordSum_eq_zero fun ⟨j, hj, he⟩ => by
      have := F.wordLen_size_ge hj; omega
    have h2 : F.bridgeSum ℓ = 0 := F.bridgeSum_eq_zero fun ⟨j, r, hj, _, he⟩ => by
      have := F.wordLen_size_ge hj; omega
    rw [h1, h2, smul_zero, smul_zero, add_zero, add_zero]
    exact norm_clW_le ℓ
  · have h0 : clW ℓ = 0 := by
      obtain ⟨ℓ, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
      rfl
    have hA : IsSelfAdjoint ((F.wordWt ℓ : ℂ) • F.wordSum ℓ) := ((F.wordSum_isRealSymm ℓ).smul _).isHermitian
    have hB : IsSelfAdjoint ((F.bridgeWt ℓ : ℂ) • F.bridgeSum ℓ) := ((F.bridgeSum_isRealSymm ℓ).smul _).isHermitian
    rw [h0, zero_add, hA.norm_add_eq_max hB]
    · refine max_le ?_ ?_
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (F.wordWt_pos ℓ).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (F.wordWt_le_one ℓ)).trans (F.norm_wordSum_le ℓ)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hF ℓ).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hF ℓ).2).trans (F.norm_bridgeSum_le ℓ)
    · rw [Matrix.smul_mul, Matrix.mul_smul, F.wordSum_mul_bridgeSum, smul_zero, smul_zero]

/-- Lines 625-628, for every word family: `W_ℓ` is real symmetric and preserves the magnetization; only the bridge
contains the weight `b_ℓ` (`= λ` for `W(λ)`), see `toW_eq`; and there are no bridges at small lengths (for `W(λ)` below `298`, see `mainFamily_bridgeSum_eq_zero`). -/
theorem toW_symmetry (ℓ : ℕ) : IsRealSymm (F.toW ℓ) ∧ PreservesMagnetization (F.toW ℓ) ∧
    F.toW ℓ = clW ℓ + (F.wordWt ℓ : ℂ) • F.wordSum ℓ + (F.bridgeWt ℓ : ℂ) • F.bridgeSum ℓ ∧
      (ℓ < 168 → F.bridgeSum ℓ = 0) := by
  obtain ⟨d, hd⟩ := clW_isDiagonal ℓ
  refine ⟨?_, ?_, F.toW_eq ℓ, fun hl => F.bridgeSum_eq_zero fun ⟨j, r, hj, hr, he⟩ => ?_⟩
  · rw [toW_eq, hd]
    exact ((IsRealSymm.diagonal d).add ((F.wordSum_isRealSymm ℓ).smul _)).add ((F.bridgeSum_isRealSymm ℓ).smul _)
  · rw [toW_eq, hd]
    refine (magSubmodule ℓ).add_mem ((magSubmodule ℓ).add_mem (diagonal_preservesMagnetization _)
      ((magSubmodule ℓ).smul_mem _ ?_)) ((magSubmodule ℓ).smul_mem _ ?_)
    · rcases F.wordSum_cases ℓ with h | ⟨j, hj, hl, h⟩
      · rw [h]; exact zero_mem _
      · rw [h]; exact wordAt_preservesMagnetization _ _
    · rcases F.bridgeSum_cases ℓ with h | ⟨j, r, hj, hr, hl, h⟩
      · rw [h]; exact zero_mem _
      · rw [h]
        exact bridgeAt_preservesMagnetization _ _ (block_disjoint_of_le (by have := F.dist_ge hj hr; omega))
  · have := F.dist_ge hj hr
    have := F.wordLen_size_ge hj
    omega

end WordFamily

/-- Lines 627-628: the bridges of `W(λ)` have length at least `298 = k_8 + 2^8`. -/
theorem mainFamily_bridgeSum_eq_zero (lam : ℝ) {ℓ : ℕ} (h : ℓ < 298) : (mainFamily lam).bridgeSum ℓ = 0 := by
  refine (mainFamily lam).bridgeSum_eq_zero fun ⟨j, r, hj, hr, he⟩ => ?_
  have hj : 8 ≤ j := hj
  have h1 : 2 ^ j ≤ r := (Finset.mem_Ico.1 hr).1
  have h2 : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have he : ℓ = wordLen j + r := he
  unfold wordLen at he
  omega

/-- The Hamiltonian of an interaction that preserves the magnetization preserves the magnetization. -/
theorem hamiltonian_mem_magSubmodule {W : Interaction} (hW : ∀ ℓ, PreservesMagnetization (W ℓ)) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) : hamiltonian W γ ω ∈ magSubmodule n := by
  unfold hamiltonian
  exact add_mem (sum_mem fun x _ => Submodule.smul_mem _ _ (diagonal_preservesMagnetization _))
    (sum_mem fun I _ => Submodule.smul_mem _ _ (placeAt_preservesMagnetization _ (hW _)))

end SpinCorrelations

end
