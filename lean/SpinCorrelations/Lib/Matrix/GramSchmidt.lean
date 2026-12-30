module

public import SpinCorrelations.Lib.Matrix.CovMeasurable

/-! Ordered Gram-Schmidt for the eigenspaces of a Hermitian matrix, with a branch for zero residuals (lines 970-974).
At level `k` the coordinate vectors are projected onto the eigenspace of `λ_k` and orthogonalized against the vectors already chosen; the first one with a
nonzero residual is normalized. This is the printed procedure "discard zero vectors", and it yields a measurable orthonormal eigenbasis, with ties. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι]

/-! ### The first nonzero column -/

/-- `‖v‖²`. -/
noncomputable def normSqVec (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem normSqVec_nonneg (v : ι → ℂ) : 0 ≤ normSqVec v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSqVec_eq_zero {v : ι → ℂ} : normSqVec v = 0 ↔ v = 0 := by
  unfold normSqVec
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h; funext i; simpa using h i (Finset.mem_univ i)
  · rintro rfl i _; simp

theorem braket_self (v : ι → ℂ) : braket v v = (normSqVec v : ℂ) := by
  unfold braket normSqVec dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, ← Complex.conj_mul']; rfl

/-- `v / ‖v‖`. -/
noncomputable def normalizeVec (v : ι → ℂ) : ι → ℂ := (((√(normSqVec v))⁻¹ : ℝ) : ℂ) • v

theorem braket_normalizeVec {v : ι → ℂ} (h : v ≠ 0) : braket (normalizeVec v) (normalizeVec v) = 1 := by
  have h1 : 0 < normSqVec v := lt_of_le_of_ne (normSqVec_nonneg v) fun e => h (normSqVec_eq_zero.1 e.symm)
  unfold normalizeVec
  rw [braket_smul_left, braket_smul_right, braket_self, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne', Complex.ofReal_one]

open Classical in
/-- The first nonzero column of `Q` in the order of the list, normalized; columns that vanish are skipped. -/
noncomputable def firstCol (Q : Matrix ι ι ℂ) : List ι → ι → ℂ
  | [] => 0
  | s :: l => if normSqVec (fun i => Q i s) = 0 then firstCol Q l else normalizeVec fun i => Q i s

theorem firstCol_spec {Q : Matrix ι ι ℂ} (l : List ι) (h : ∃ s ∈ l, (fun i => Q i s) ≠ 0) :
    ∃ s, (fun i => Q i s) ≠ 0 ∧ firstCol Q l = normalizeVec fun i => Q i s := by
  induction l with
  | nil => obtain ⟨s, hs, -⟩ := h; simp at hs
  | cons a l ih =>
    unfold firstCol
    split_ifs with ha
    · refine ih ?_
      obtain ⟨s, hs, h1⟩ := h
      rcases List.mem_cons.1 hs with rfl | hs
      · exact (h1 (normSqVec_eq_zero.1 ha)).elim
      · exact ⟨s, hs, h1⟩
    · exact ⟨a, fun h1 => ha (normSqVec_eq_zero.2 h1), rfl⟩

section measurable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_normSqVec {v : Ω → ι → ℂ} (h : ∀ i, Measurable fun ω => v ω i) : Measurable fun ω => normSqVec (v ω) :=
  Finset.measurable_fun_sum _ fun i _ => (h i).norm.pow_const 2

theorem measurable_normalizeVec {v : Ω → ι → ℂ} (h : ∀ i, Measurable fun ω => v ω i) (i : ι) : Measurable fun ω => normalizeVec (v ω) i :=
  (Complex.measurable_ofReal.comp (measurable_normSqVec h).sqrt.inv).mul (h i)

theorem measurable_firstCol {Q : Ω → Matrix ι ι ℂ} (h : Measurable Q) (l : List ι) (i : ι) : Measurable fun ω => firstCol (Q ω) l i := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have hc : ∀ i, Measurable fun ω => Q ω i a := fun i => h.eval_matrix
    have e : (fun ω => firstCol (Q ω) (a :: l) i) =
        fun ω => if normSqVec (fun i => Q ω i a) = 0 then firstCol (Q ω) l i else normalizeVec (fun i => Q ω i a) i := by
      funext ω; rw [firstCol]; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite ((measurable_normSqVec hc) (measurableSet_singleton 0)) ih (measurable_normalizeVec hc i)

theorem measurable_ketbra {v w : Ω → ι → ℂ} (hv : ∀ i, Measurable fun ω => v ω i) (hw : ∀ i, Measurable fun ω => w ω i) :
    Measurable fun ω => ketbra (v ω) (w ω) :=
  Measurable.of_eval_matrix _ fun i j => (hv i).mul (continuous_star.measurable.comp (hw j))

end measurable

/-! ### Gram-Schmidt along the levels -/

variable [DecidableEq ι]

/-- `∑_{j<k} |w_j⟩⟨w_j|` after `k` steps; `P j` is the projection onto the eigenspace of the `j`-th level. -/
noncomputable def gsState (P : ℕ → Matrix ι ι ℂ) (l : List ι) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | k + 1 => gsState P l k + ketbra (firstCol (P k * (1 - gsState P l k)) l) (firstCol (P k * (1 - gsState P l k)) l)

/-- The `k`-th vector: the first nonzero residual among the projected coordinate vectors, normalized. -/
noncomputable def gsVec (P : ℕ → Matrix ι ι ℂ) (l : List ι) (k : ℕ) : ι → ℂ := firstCol (P k * (1 - gsState P l k)) l

theorem gsState_eq_sum (P : ℕ → Matrix ι ι ℂ) (l : List ι) (k : ℕ) :
    gsState P l k = ∑ j ∈ Finset.range k, ketbra (gsVec P l j) (gsVec P l j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem measurable_gsState {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Matrix ι ι ℂ} (hP : ∀ k, Measurable fun ω => P ω k) (l : List ι) (k : ℕ) :
    Measurable fun ω => gsState (P ω) l k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h : ∀ i, Measurable fun ω => firstCol (P ω k * (1 - gsState (P ω) l k)) l i :=
      measurable_firstCol (measurable_matMul (hP k) (measurable_matSub measurable_const ih)) l
    exact measurable_matAdd ih (measurable_ketbra h h)

theorem measurable_gsVec {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Matrix ι ι ℂ} (hP : ∀ k, Measurable fun ω => P ω k) (l : List ι) (k : ℕ)
    (i : ι) : Measurable fun ω => gsVec (P ω) l k i :=
  measurable_firstCol (measurable_matMul (hP k) (measurable_matSub measurable_const (measurable_gsState hP l k))) l i

theorem IsSpectralProjection.mul_eq_smul {A P : Matrix ι ι ℂ} (hA : A.IsHermitian) {E : ℝ} (hP : IsSpectralProjection A {E} P) :
    A * P = (E : ℂ) • P := by
  refine ext_eigenvectorBasis hA fun i => ?_
  have h := hP _ _ (mulVec_eigenvectorBasis_ofReal hA i)
  rw [← mulVec_mulVec, smul_mulVec]
  by_cases hi : hA.eigenvalues i ∈ ({E} : Set ℝ)
  · rw [h.1 hi, mulVec_eigenvectorBasis_ofReal, show hA.eigenvalues i = E from hi]
  · rw [h.2 hi, mulVec_zero, smul_zero]

/-- The vectors chosen by the procedure are orthonormal eigenvectors, the `k`-th one for the `k`-th level. `lam` lists the levels with multiplicity:
`tr P_k` is the number of `j < N` with `λ_j = λ_k`. -/
theorem gsVec_spec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {N : ℕ} {lam : ℕ → ℝ} {P : ℕ → Matrix ι ι ℂ}
    (hP : ∀ k < N, IsSpectralProjection A {lam k} (P k))
    (ht : ∀ k < N, (P k).trace = (((Finset.range N).filter fun j => lam j = lam k).card : ℂ)) {l : List ι} (hl : ∀ s, s ∈ l) :
    ∀ k ≤ N, (∀ j < k, A *ᵥ gsVec P l j = ((lam j : ℝ) : ℂ) • gsVec P l j) ∧
      ∀ i < k, ∀ j < k, braket (gsVec P l i) (gsVec P l j) = if i = j then 1 else 0 := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set w := gsVec P l with hw
    set S := gsState P l k with hS
    have hSs : S = ∑ j ∈ Finset.range k, ketbra (w j) (w j) := gsState_eq_sum P l k
    have hPk := (hP k hk).isStarProjection hA
    have hPw : ∀ j < k, P k *ᵥ w j = if lam j = lam k then w j else 0 := fun j hj => by
      have h := hP k hk _ _ (ih1 j hj)
      split_ifs with h1
      · exact h.1 h1
      · exact h.2 h1
    have hSw : ∀ j < k, S *ᵥ w j = w j := fun j hj => by
      rw [hSs, Matrix.sum_mulVec, Finset.sum_eq_single j]
      · rw [ketbra_mulVec, ih2 j hj j hj]; simp
      · intro i hi hij
        rw [ketbra_mulVec, ih2 i (Finset.mem_range.1 hi) j hj, ite_eq_right hij, zero_smul]
      · exact fun h => (h (Finset.mem_range.2 hj)).elim
    have hSh : Sᴴ = S := by
      rw [hSs, conjTranspose_sum]; exact Finset.sum_congr rfl fun j _ => ketbra_conjTranspose _ _
    have hSi : S * S = S := by
      conv_lhs => rw [hSs, Finset.mul_sum, ← hSs]
      conv_rhs => rw [hSs]
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold ketbra; rw [mul_vecMulVec, hSw j (Finset.mem_range.1 hj)]
    have hPS : P k * S = ∑ j ∈ (Finset.range k).filter (fun j => lam j = lam k), ketbra (w j) (w j) := by
      rw [hSs, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold ketbra; rw [mul_vecMulVec, hPw j (Finset.mem_range.1 hj)]
      split_ifs <;> simp
    have hcomm : Commute (P k) S := by
      have h1 : (P k * S)ᴴ = P k * S := by
        rw [hPS, conjTranspose_sum]; exact Finset.sum_congr rfl fun j _ => ketbra_conjTranspose _ _
      rw [conjTranspose_mul, hSh, show (P k)ᴴ = P k from hPk.isSelfAdjoint] at h1
      exact h1.symm
    set Q := P k * (1 - S) with hQ
    have hQ0 : Q ≠ 0 := fun h0 => by
      have h1 : P k = P k * S := by
        have : P k * (1 - S) = 0 := h0
        rwa [mul_sub, mul_one, sub_eq_zero] at this
      have h2 := congrArg Matrix.trace h1
      rw [ht k hk, hPS, Matrix.trace_sum, Finset.sum_congr rfl (fun j hj => by
        have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        rw [trace_ketbra_self, ih2 j hj' j hj', ite_eq_left rfl])] at h2
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have h3 : ((Finset.range N).filter fun j => lam j = lam k).card = ((Finset.range k).filter fun j => lam j = lam k).card := by exact_mod_cast h2
      refine absurd h3 (Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega)), fun h => ?_⟩).ne'
      have := Finset.mem_range.1 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, rfl⟩))).1
      omega
    obtain ⟨s, hs0, hs⟩ : ∃ s, (fun i => Q i s) ≠ 0 ∧ w k = normalizeVec fun i => Q i s := by
      refine firstCol_spec l ?_
      by_contra hne
      push Not at hne
      exact hQ0 (Matrix.ext fun i s => congrFun (hne s (hl s)) i)
    have hs' : w k = (((√(normSqVec fun i => Q i s))⁻¹ : ℝ) : ℂ) • (Q *ᵥ Pi.single s 1) := by
      rw [hs, mulVec_single_one]; rfl
    have h1 : braket (w k) (w k) = 1 := by rw [hs]; exact braket_normalizeVec hs0
    have h2 : A *ᵥ w k = ((lam k : ℝ) : ℂ) • w k := by
      rw [hs', mulVec_smul, mulVec_mulVec, hQ, ← Matrix.mul_assoc, (hP k hk).mul_eq_smul hA, Matrix.smul_mul, smul_mulVec, smul_comm]
    have h3 : S *ᵥ w k = 0 := by
      have : S * Q = 0 := by rw [hQ, ← Matrix.mul_assoc, ← hcomm.eq, Matrix.mul_assoc, mul_sub, mul_one, hSi, sub_self, mul_zero]
      rw [hs', mulVec_smul, mulVec_mulVec, this, zero_mulVec, smul_zero]
    have h4 : ∀ j < k, braket (w j) (w k) = 0 := fun j hj => by
      have h5 := braket_mulVec S (w j) (w k)
      rw [h3, hSh, hSw j hj] at h5
      rw [← h5]; simp [braket]
    refine ⟨fun j hj => ?_, fun i hi j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [ih1 j hj, h2]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih2 i hi j hj
      · rw [h4 i hi, ite_eq_right hi.ne]
      · rw [← star_braket, h4 j hj, star_zero, ite_eq_right hj.ne']
      · rw [h1, ite_eq_left rfl]

end SpinCorrelations

end
