module

public import SpinCorrelations.Lib.Matrix.WordRotation

/-! Test cases for the conventions of lines 960-975: a diagonal matrix whose order crosses the order of the labels, and vanishing own overlaps, and
repeated spectra. For the last case the matrix with all entries 1 in dimension 3 (eigenvalues 3, 0, 0) is computed through all steps: projections,
Gram-Schmidt with a zero residual, labels with a tie, and the phases. -/

@[expose] public section

namespace SpinCorrelations

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem revRank_comp {d : ι → ℝ} (hd : Function.Injective d) (π : Equiv.Perm ι) (e : ι ≃ Fin (Fintype.card ι)) (s : ι) :
    revRank (fun s => d (π s)) e s = revRank d e (π s) := by
  classical
  have h : ∀ (g : ι → ℝ), Function.Injective g → ∀ a b, Before g e a b ↔ g a < g b := fun g hg a b =>
    ⟨fun h => h.resolve_right fun h => absurd (hg h.1 ▸ h.2) (lt_irrefl _), Or.inl⟩
  have h2 : rankOf (fun s => d (π s)) e s = rankOf d e (π s) := by
    unfold rankOf
    refine Finset.card_bij (fun a _ => π a) (fun a ha => ?_) (fun _ _ _ _ hab => π.injective hab) fun b hb => ⟨π.symm b, ?_, π.apply_symm_apply b⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h d hd _ _).2 ((h _ (hd.comp π.injective) _ _).1 (Finset.mem_filter.1 ha).2)⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (h _ (hd.comp π.injective) _ _).2 ?_⟩
      simpa using (h d hd _ _).1 (Finset.mem_filter.1 hb).2
  exact Fin.ext (by simp only [revRank, h2])

/-- For a diagonal matrix with distinct entries `d` and the labels `d ∘ π`, the unitary is the permutation `|s⟩ ↦ |π s⟩`. -/
theorem matchedU_diagonal_perm {d : ι → ℝ} (hd : Function.Injective d) (π : Equiv.Perm ι) (e : ι ≃ Fin (Fintype.card ι)) (s i : ι) :
    matchedU (isHermitian_diagonal_ofReal d) (fun s => d (π s)) e i s = if i = π s then 1 else 0 := by
  set U := matchedU (isHermitian_diagonal_ofReal d) (fun s => d (π s)) e with hU
  have h0 : ∀ i, i ≠ π s → U i s = 0 := fun i hi => by
    have h1 := congrFun (congrFun (mul_matchedU (isHermitian_diagonal_ofReal d) (fun s => d (π s)) e) i) s
    rw [diagonal_mul, mul_diagonal, matchedLevel, revRank_comp hd, eigenvalues₀_diagonal_revRank, mul_comm] at h1
    by_contra hne
    exact hi (hd (Complex.ofReal_injective (mul_left_cancel₀ hne h1)))
  have h1 : star (U (π s) s) * U (π s) s = 1 := by
    have h2 := congrFun (congrFun (mem_unitaryGroup_iff'.1 (matchedU_mem_unitaryGroup (isHermitian_diagonal_ofReal d) (fun s => d (π s)) e)) s) s
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (π s) (fun i _ hi => by rw [← hU, h0 i hi, mul_zero])
      fun h => absurd (Finset.mem_univ _) h] at h2
    exact h2
  have h2 : ∃ x : ℝ, 0 ≤ x ∧ U (π s) s = x := by
    by_cases hs : π s = s
    · rw [hs]; exact matchedU_diag_nonneg _ _ _ s
    · have hne : U (π s) s ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
      obtain ⟨x, hx, h3⟩ := matchedU_first_pos _ _ _ (h0 s (Ne.symm hs)) hne fun j hj => h0 j fun h => absurd (h ▸ hj) (lt_irrefl _)
      exact ⟨x, hx.le, h3⟩
  split_ifs with hi
  · obtain ⟨x, hx, h3⟩ := h2
    rw [hi, h3]
    rw [h3, Complex.star_def, Complex.conj_ofReal] at h1
    have h4 : x * x = 1 := by exact_mod_cast h1
    rw [show x = 1 by nlinarith, Complex.ofReal_one]
  · exact h0 i hi

/-- Test case, order of the diagonal crossing the order of the labels: for `t = 0` and distinct numbers `s·v`, in whatever order they are,
`U_I = 1`. -/
theorem rotU_zero {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective fun s : SignVec m => signDot s v) : rotU v 0 = 1 := by
  have h : opK v 0 = diagonal fun s => (signDot s v : ℂ) := by unfold opK; rw [Complex.ofReal_zero, zero_smul, add_zero]
  ext i s
  refine Eq.trans ?_ (Matrix.one_apply (i := i) (j := s)).symm
  have h1 := matchedU_diagonal_perm hv 1 (lexEnum m) s i
  unfold rotU
  simp only [h]
  exact h1

/-- Test case, vanishing own overlap: for `A = diag(0,1)` and labels in the opposite order the unitary is the exchange of the two basis vectors, with
overlaps `⟨s|U|s⟩ = 0` and positive first nonzero coordinates. -/
theorem matchedU_zero_overlap (e : Fin 2 ≃ Fin (Fintype.card (Fin 2))) (s : Fin 2) :
    matchedU (isHermitian_diagonal_ofReal ![0, 1]) (fun s => ![0, 1] (Equiv.swap 0 1 s)) e s s = 0 ∧
      matchedU (isHermitian_diagonal_ofReal ![0, 1]) (fun s => ![0, 1] (Equiv.swap 0 1 s)) e (Equiv.swap 0 1 s) s = 1 := by
  have hd : Function.Injective (![0, 1] : Fin 2 → ℝ) := by intro a b; fin_cases a <;> fin_cases b <;> simp
  rw [matchedU_diagonal_perm hd, matchedU_diagonal_perm hd, ite_eq_left rfl]
  refine ⟨ite_eq_right ?_, rfl⟩
  fin_cases s <;> decide

/-! ### Repeated spectrum -/

/-- Test case, repeated spectrum: for `A = 1` every factor is `1`, and the projection is the identity, of rank `card ι`. -/
theorem levelProj_one (k : Fin (Fintype.card ι)) : levelProj (isHermitian_one : (1 : Matrix ι ι ℂ).IsHermitian) k = 1 := by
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

/-- Hermitian matrices with the same characteristic polynomial have the same ordered eigenvalues. -/
theorem eigenvalues₀_eq_of_charpoly_eq {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  refine antitone_fin_unique hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone ?_
  have h1 := congrArg (Multiset.map Complex.re)
    (hA.roots_charpoly_eq_eigenvalues₀.symm.trans ((congrArg Polynomial.roots h).trans hB.roots_charpoly_eq_eigenvalues₀))
  rw [Multiset.map_map, Multiset.map_map] at h1
  exact h1

omit [DecidableEq ι] in
/-- A positive multiple of a unit vector is normalized to this vector. -/
theorem normalizeVec_of_eq_smul {v w : ι → ℂ} {c : ℝ} (hc : 0 < c) (hw : normSqVec w = 1) (h : v = (c : ℂ) • w) : normalizeVec v = w := by
  have h1 : normSqVec v = c ^ 2 := by
    rw [h, ← mul_one (c ^ 2), ← hw]
    unfold normSqVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold normalizeVec
  rw [h1, Real.sqrt_sq hc.le, h, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]

theorem phaseOf_of_pos {x : ℝ} (h : 0 < x) : phaseOf (x : ℂ) = 1 := by
  unfold phaseOf
  rw [Complex.star_def, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, ← Complex.ofReal_mul, inv_mul_cancel₀ h.ne',
    Complex.ofReal_one]

theorem phaseOf_of_neg {x : ℝ} (h : x < 0) : phaseOf (x : ℂ) = -1 := by
  unfold phaseOf
  rw [Complex.star_def, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h, ← Complex.ofReal_mul, inv_neg, neg_mul,
    inv_mul_cancel₀ h.ne, Complex.ofReal_neg, Complex.ofReal_one]

/-- The matrix with all entries 1; its eigenvalues are 3, 0, 0. -/
def onesMat : Matrix (Fin 3) (Fin 3) ℂ := of fun _ _ => 1

theorem onesMat_apply (i j : Fin 3) : onesMat i j = 1 := rfl

theorem onesMat_isHermitian : onesMat.IsHermitian := by
  ext i j; simp [onesMat]

/-- The labels 0, 0, 3, with a tie. -/
def tieLabels : Fin 3 → ℝ := ![0, 0, 3]

/-- The natural enumeration of `Fin 3`. -/
def natEnum : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm

theorem onesMat_eigenvalues₀ : onesMat_isHermitian.eigenvalues₀ = (isHermitian_diagonal_ofReal tieLabels).eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
  rw [charpoly_diagonal, Fin.prod_univ_three, Matrix.charpoly, det_fin_three]
  have h : (Polynomial.C 3 : Polynomial ℂ) = 3 := map_ofNat Polynomial.C 3
  simp [onesMat, tieLabels, h]
  ring

/-- The label convention: the eigenvalue matched with `s` is `0, 0, 3` for `s = 0, 1, 2`, for every enumeration. -/
theorem matchedLevel_onesMat (e : Fin 3 ≃ Fin (Fintype.card (Fin 3))) (s : Fin 3) :
    matchedLevel onesMat_isHermitian tieLabels e s = tieLabels s := by
  unfold matchedLevel
  rw [onesMat_eigenvalues₀, eigenvalues₀_diagonal_revRank]

/-- The tie is broken by the enumeration: the decreasing positions of the labels `0, 1, 2` are `2, 1, 0`. -/
theorem revRank_tieLabels (s : Fin 3) : (revRank tieLabels natEnum s : ℕ) = 2 - s := by
  classical
  have h : ∀ a b : Fin 3, Before tieLabels natEnum a b ↔ a < b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Before, tieLabels, natEnum]
    decide
  have h1 : rankOf tieLabels natEnum s = s := by
    unfold rankOf
    simp only [h]
    fin_cases s <;> decide
  simp only [revRank, h1, Fintype.card_fin]

theorem onesMat_eigenvalues₀_apply (s : Fin 3) (h : 2 - (s : ℕ) < Fintype.card (Fin 3)) :
    onesMat_isHermitian.eigenvalues₀ ⟨2 - s, h⟩ = tieLabels s := by
  rw [← matchedLevel_onesMat natEnum s]
  unfold matchedLevel
  exact congrArg _ (Fin.ext (revRank_tieLabels s).symm)

omit [DecidableEq ι] in
theorem firstCol_cons_of_eq_smul {Q : Matrix ι ι ℂ} {s : ι} {l : List ι} {w : ι → ℂ} {c : ℝ} (hc : 0 < c) (hw : normSqVec w = 1)
    (h : (fun i => Q i s) = (c : ℂ) • w) : firstCol Q (s :: l) = w := by
  unfold firstCol
  rw [ite_eq_right, normalizeVec_of_eq_smul hc hw h]
  intro h0
  have h1 : (c : ℂ) • w = 0 := h ▸ normSqVec_eq_zero.1 h0
  have h2 : w = 0 := (smul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hc.ne')
  rw [normSqVec_eq_zero.2 h2] at hw
  exact zero_ne_one hw

omit [DecidableEq ι] in
theorem firstCol_cons_of_zero {Q : Matrix ι ι ℂ} {s : ι} {l : List ι} (h : (fun i => Q i s) = 0) : firstCol Q (s :: l) = firstCol Q l := by
  rw [firstCol, ite_eq_left (normSqVec_eq_zero.2 h)]

theorem onesMat_mul_self : onesMat * onesMat = (3 : ℂ) • onesMat := by
  ext i j; simp [onesMat, Matrix.mul_apply]

theorem onesMat_relation {E : ℝ} {φ : Fin 3 → ℂ} (h : onesMat *ᵥ φ = (E : ℂ) • φ) : (E : ℂ) • ((E : ℂ) - 3) • φ = 0 := by
  have h1 : onesMat *ᵥ (onesMat *ᵥ φ) = (3 : ℂ) • (onesMat *ᵥ φ) := by rw [mulVec_mulVec, onesMat_mul_self, smul_mulVec]
  rw [h, mulVec_smul, h] at h1
  rw [sub_smul, smul_sub, h1, smul_comm, sub_self]

/-- The projection for the simple eigenvalue 3. -/
theorem isSpectralProjection_onesMat_three : IsSpectralProjection onesMat {3} ((1 / 3 : ℂ) • onesMat) := by
  intro E φ h
  rw [smul_mulVec, h]
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · rw [Set.mem_singleton_iff.1 hE, smul_smul]; norm_num
  · have h1 := onesMat_relation h
    have h2 : (E : ℂ) - 3 ≠ 0 := fun h2 => hE (by exact_mod_cast sub_eq_zero.1 h2)
    rw [smul_comm] at h1
    rw [(smul_eq_zero.1 h1).resolve_left h2, smul_zero]

/-- The projection for the double eigenvalue 0. -/
theorem isSpectralProjection_onesMat_zero : IsSpectralProjection onesMat {0} (1 - (1 / 3 : ℂ) • onesMat) := by
  intro E φ h
  rw [sub_mulVec, one_mulVec, smul_mulVec, h]
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · rw [Set.mem_singleton_iff.1 hE]; simp
  · have h2 : (E : ℂ) ≠ 0 := fun h2 => hE (by exact_mod_cast h2)
    have h3 := (smul_eq_zero.1 (onesMat_relation h)).resolve_left h2
    rw [sub_smul, sub_eq_zero] at h3
    rw [h3, smul_smul]; norm_num

theorem levelProjN_onesMat (s : Fin 3) {P : Matrix (Fin 3) (Fin 3) ℂ} (h : IsSpectralProjection onesMat {tieLabels s} P) :
    levelProjN onesMat_isHermitian (2 - s) = P := by
  have hk : 2 - (s : ℕ) < Fintype.card (Fin 3) := by rw [Fintype.card_fin]; omega
  unfold levelProjN
  rw [dite_eq_left hk]
  refine ext_eigenvectorBasis onesMat_isHermitian fun i => ?_
  have h1 := isSpectralProjection_levelProj onesMat_isHermitian ⟨2 - s, hk⟩
  rw [onesMat_eigenvalues₀_apply] at h1
  have h2 := h1 _ _ (mulVec_eigenvectorBasis_ofReal onesMat_isHermitian i)
  have h3 := h _ _ (mulVec_eigenvectorBasis_ofReal onesMat_isHermitian i)
  by_cases hi : onesMat_isHermitian.eigenvalues i ∈ ({tieLabels s} : Set ℝ)
  · rw [h2.1 hi, h3.1 hi]
  · rw [h2.2 hi, h3.2 hi]

theorem levelProjN_onesMat_values : levelProjN onesMat_isHermitian 0 = (1 / 3 : ℂ) • onesMat ∧
    levelProjN onesMat_isHermitian 1 = 1 - (1 / 3 : ℂ) • onesMat ∧ levelProjN onesMat_isHermitian 2 = 1 - (1 / 3 : ℂ) • onesMat :=
  ⟨levelProjN_onesMat 2 isSpectralProjection_onesMat_three, levelProjN_onesMat 1 isSpectralProjection_onesMat_zero,
    levelProjN_onesMat 0 isSpectralProjection_onesMat_zero⟩

/-- `(1,1,1)/√3`, `(2,-1,-1)/√6`, `(0,1,-1)/√2`. -/
noncomputable def onesBasis (k : ℕ) : Fin 3 → ℂ :=
  if k = 0 then ((√3)⁻¹ : ℝ) • ![1, 1, 1] else if k = 1 then ((√6)⁻¹ : ℝ) • ![2, -1, -1] else ((√2)⁻¹ : ℝ) • ![0, 1, -1]

theorem ofReal_inv_sqrt_mul_self {x : ℝ} (h : 0 < x) : (((√x)⁻¹ : ℝ) : ℂ) * (((√x)⁻¹ : ℝ) : ℂ) = ((x⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h.le]

theorem normSqVec_onesBasis (k : ℕ) : normSqVec (onesBasis k) = 1 := by
  have h : ∀ x : ℝ, 0 < x → ((√x)⁻¹) ^ 2 = x⁻¹ := fun x hx => by rw [inv_pow, Real.sq_sqrt hx.le]
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h6 := h 6 (by norm_num)
  unfold normSqVec onesBasis
  split_ifs
  all_goals
    simp only [Fin.sum_univ_three, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2, h3, h6]
    simp
    norm_num

theorem enumList_natEnum : enumList natEnum = [0, 1, 2] := by
  unfold enumList natEnum
  rfl

/-- Gram-Schmidt for the matrix with all entries 1: at the double level 0 the first coordinate vector gives `(2,-1,-1)/√6`; at the next step its residual
is zero, it is skipped, and the second coordinate vector gives `(0,1,-1)/√2`. -/
theorem levelVec_onesMat : levelVec onesMat_isHermitian natEnum 0 = onesBasis 0 ∧ levelVec onesMat_isHermitian natEnum 1 = onesBasis 1 ∧
    levelVec onesMat_isHermitian natEnum 2 = onesBasis 2 := by
  obtain ⟨p0, p1, p2⟩ := levelProjN_onesMat_values
  have r2 := ofReal_inv_sqrt_mul_self (x := 2) (by norm_num)
  have r3 := ofReal_inv_sqrt_mul_self (x := 3) (by norm_num)
  have r6 := ofReal_inv_sqrt_mul_self (x := 6) (by norm_num)
  have i2 : 0 < (√2)⁻¹ := by positivity
  have i3 : 0 < (√3)⁻¹ := by positivity
  have i6 : 0 < 2 * (√6)⁻¹ := by positivity
  have h0 : levelVec onesMat_isHermitian natEnum 0 = onesBasis 0 := by
    unfold levelVec gsVec
    rw [enumList_natEnum, p0]
    refine firstCol_cons_of_eq_smul i3 (normSqVec_onesBasis 0) ?_
    funext i
    fin_cases i <;> simp [gsState, onesMat_apply, onesBasis] <;> push_cast at r3 <;> linear_combination -r3
  have s1 : gsState (levelProjN onesMat_isHermitian) (enumList natEnum) 1 = (1 / 3 : ℂ) • onesMat := by
    rw [gsState_eq_sum, Finset.sum_range_one]
    change ketbra (levelVec onesMat_isHermitian natEnum 0) (levelVec onesMat_isHermitian natEnum 0) = _
    rw [h0]
    ext i j
    push_cast at r3
    fin_cases i <;> fin_cases j <;> simp [ketbra, vecMulVec_apply, onesMat, onesBasis] <;> linear_combination r3
  have h1 : levelVec onesMat_isHermitian natEnum 1 = onesBasis 1 := by
    unfold levelVec gsVec
    rw [s1, enumList_natEnum, p1]
    refine firstCol_cons_of_eq_smul i6 (normSqVec_onesBasis 1) ?_
    funext i
    push_cast at r6
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, onesMat_apply, onesBasis]
    all_goals first | linear_combination 2 * r6 | linear_combination -2 * r6 | linear_combination -4 * r6
  have s2 : gsState (levelProjN onesMat_isHermitian) (enumList natEnum) 2 =
      (1 / 3 : ℂ) • onesMat + (1 / 6 : ℂ) • !![4, -2, -2; -2, 1, 1; -2, 1, 1] := by
    have h : gsState (levelProjN onesMat_isHermitian) (enumList natEnum) 2 = gsState (levelProjN onesMat_isHermitian) (enumList natEnum) 1 +
        ketbra (levelVec onesMat_isHermitian natEnum 1) (levelVec onesMat_isHermitian natEnum 1) := rfl
    rw [h, s1, h1]
    congr 1
    ext i j
    push_cast at r6
    fin_cases i <;> fin_cases j <;> simp [ketbra, vecMulVec_apply, onesBasis]
    all_goals first | linear_combination r6 | linear_combination 2 * r6 | linear_combination -2 * r6 | linear_combination 4 * r6
  have q2 : (1 - (1 / 3 : ℂ) • onesMat) * (1 - ((1 / 3 : ℂ) • onesMat + (1 / 6 : ℂ) • !![4, -2, -2; -2, 1, 1; -2, 1, 1])) =
      (1 / 2 : ℂ) • !![0, 0, 0; 0, 1, -1; 0, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, onesMat_apply] <;> norm_num
  refine ⟨h0, h1, ?_⟩
  unfold levelVec gsVec
  rw [s2, enumList_natEnum, p2, q2, firstCol_cons_of_zero]
  · refine firstCol_cons_of_eq_smul i2 (normSqVec_onesBasis 2) ?_
    funext i
    push_cast at r2
    fin_cases i <;> simp [onesBasis]
    all_goals first | linear_combination r2 | linear_combination -r2
  · funext i
    fin_cases i <;> simp

/-- The matched unitary for the matrix with all entries 1 and the labels `0, 0, 3`, with columns `(0,1,-1)/√2`, `(-2,1,1)/√6`, `(1,1,1)/√3`. The first
column has own overlap 0 and its first nonzero coordinate is positive; in the second one the phase turns the Gram-Schmidt vector `(2,-1,-1)/√6` around, so that
the own overlap is positive. -/
theorem matchedU_onesMat (i : Fin 3) : matchedU onesMat_isHermitian tieLabels natEnum i 0 = onesBasis 2 i ∧
    matchedU onesMat_isHermitian tieLabels natEnum i 1 = -onesBasis 1 i ∧ matchedU onesMat_isHermitian tieLabels natEnum i 2 = onesBasis 0 i := by
  obtain ⟨h0, h1, h2⟩ := levelVec_onesMat
  have hU : ∀ s, matchedU onesMat_isHermitian tieLabels natEnum i s =
      phaseOf (firstCoord (levelVec onesMat_isHermitian natEnum (2 - s)) [s, 0, 1, 2]) * levelVec onesMat_isHermitian natEnum (2 - s) i := fun s => by
    rw [← revRank_tieLabels s, ← enumList_natEnum]; rfl
  have i2 : 0 < (√2)⁻¹ := by positivity
  have i3 : 0 < (√3)⁻¹ := by positivity
  have i6 : -(√6)⁻¹ < 0 := neg_lt_zero.2 (by positivity)
  have c2 : firstCoord (onesBasis 2) [0, 0, 1, 2] = (((√2)⁻¹ : ℝ) : ℂ) := by
    refine firstCoord_eq (i := 1) (l₁ := [0, 0]) (l₂ := [2]) ?_ rfl ?_ |>.trans ?_ <;> simp [onesBasis]
  have c1 : firstCoord (onesBasis 1) [1, 0, 1, 2] = ((-(√6)⁻¹ : ℝ) : ℂ) := by
    refine firstCoord_eq (i := 1) (l₁ := []) (l₂ := [0, 1, 2]) ?_ rfl ?_ |>.trans ?_ <;> simp [onesBasis]
  have c0 : firstCoord (onesBasis 0) [2, 0, 1, 2] = (((√3)⁻¹ : ℝ) : ℂ) := by
    refine firstCoord_eq (i := 2) (l₁ := []) (l₂ := [0, 1, 2]) ?_ rfl ?_ |>.trans ?_ <;> simp [onesBasis]
  refine ⟨(hU 0).trans ?_, (hU 1).trans ?_, (hU 2).trans ?_⟩
  · change phaseOf (firstCoord (levelVec _ _ 2) [0, 0, 1, 2]) * levelVec _ _ 2 i = _
    rw [h2, c2, phaseOf_of_pos i2, one_mul]
  · change phaseOf (firstCoord (levelVec _ _ 1) [1, 0, 1, 2]) * levelVec _ _ 1 i = _
    rw [h1, c1, phaseOf_of_neg i6, neg_one_mul]
  · change phaseOf (firstCoord (levelVec _ _ 0) [2, 0, 1, 2]) * levelVec _ _ 0 i = _
    rw [h0, c0, phaseOf_of_pos i3, one_mul]

/-- The three explicit vectors are orthonormal eigenvectors for `3, 0, 0`. -/
theorem onesBasis_spec : (∀ k : Fin 3, onesMat *ᵥ onesBasis k = ((![3, 0, 0] : Fin 3 → ℂ) k) • onesBasis k) ∧
    ∀ j k : Fin 3, braket (onesBasis j) (onesBasis k) = if j = k then 1 else 0 := by
  have r2 := ofReal_inv_sqrt_mul_self (x := 2) (by norm_num)
  have r3 := ofReal_inv_sqrt_mul_self (x := 3) (by norm_num)
  have r6 := ofReal_inv_sqrt_mul_self (x := 6) (by norm_num)
  push_cast at r2 r3 r6
  refine ⟨fun k => ?_, fun j k => ?_⟩
  · funext i
    fin_cases k <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, onesMat_apply, onesBasis] <;> ring
  · by_cases h : j = k
    · subst h
      rw [braket_self, normSqVec_onesBasis, ite_eq_left rfl, Complex.ofReal_one]
    · rw [ite_eq_right h]
      fin_cases j <;> fin_cases k <;> simp_all [braket, dotProduct, Fin.sum_univ_three, onesBasis, Complex.conj_ofNat] <;> ring

/-- Test case, repeated spectrum, all conventions of lines 960-975 together: `U` is unitary, `U|s⟩` is an eigenvector for the eigenvalue `0, 0, 3` matched
with the label, the own overlaps are `0`, `1/√6`, `1/√3`, and the first nonzero coordinate of the column with own overlap 0 is `1/√2`. -/
theorem matchedU_onesMat_spec :
    matchedU onesMat_isHermitian tieLabels natEnum ∈ unitaryGroup (Fin 3) ℂ ∧
      onesMat * matchedU onesMat_isHermitian tieLabels natEnum =
        matchedU onesMat_isHermitian tieLabels natEnum * diagonal (fun s => (tieLabels s : ℂ)) ∧
      matchedU onesMat_isHermitian tieLabels natEnum 0 0 = 0 ∧ matchedU onesMat_isHermitian tieLabels natEnum 1 0 = (((√2)⁻¹ : ℝ) : ℂ) ∧
      matchedU onesMat_isHermitian tieLabels natEnum 1 1 = (((√6)⁻¹ : ℝ) : ℂ) ∧
      matchedU onesMat_isHermitian tieLabels natEnum 2 2 = (((√3)⁻¹ : ℝ) : ℂ) := by
  refine ⟨matchedU_mem_unitaryGroup _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_matchedU]; simp only [matchedLevel_onesMat]
  · rw [(matchedU_onesMat 0).1]; simp [onesBasis]
  · rw [(matchedU_onesMat 1).1]; simp [onesBasis]
  · rw [(matchedU_onesMat 1).2.1]; simp [onesBasis]
  · rw [(matchedU_onesMat 2).2.2]; simp [onesBasis]

end SpinCorrelations

end
