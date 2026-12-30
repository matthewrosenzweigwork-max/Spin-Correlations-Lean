module

public import SpinCorrelations.Lib.Matrix.Rank

/-! The unitary that maps `|s⟩` to the eigenvector of `A` whose eigenvalue has the rank of `d_s`, with the printed conventions for labels and phases
(lines 960-975): measurable in `A` and `d`, ties allowed. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

variable {ι : Type*}

/-! ### The phase -/

open Classical in
/-- The first nonzero value of `w` along the list; `1` if there is none. -/
noncomputable def firstCoord (w : ι → ℂ) : List ι → ℂ
  | [] => 1
  | i :: l => if w i = 0 then firstCoord w l else w i

theorem firstCoord_ne_zero (w : ι → ℂ) (l : List ι) : firstCoord w l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons i l ih => unfold firstCoord; split_ifs with h; exacts [ih, h]

theorem firstCoord_eq {w : ι → ℂ} {l : List ι} {i : ι} (hi : w i ≠ 0) {l₁ l₂ : List ι} (h : l = l₁ ++ i :: l₂)
    (h0 : ∀ j ∈ l₁, w j = 0) : firstCoord w l = w i := by
  subst h
  induction l₁ with
  | nil => rw [List.nil_append, firstCoord, ite_eq_right hi]
  | cons j l ih =>
    rw [List.cons_append, firstCoord, ite_eq_left (h0 j List.mem_cons_self)]
    exact ih fun j hj => h0 j (List.mem_cons_of_mem _ hj)

/-- `c̄/|c|`, the phase that makes `c` positive. -/
noncomputable def phaseOf (c : ℂ) : ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) * star c

theorem phaseOf_mul_self (c : ℂ) : phaseOf c * c = (‖c‖ : ℂ) := by
  unfold phaseOf
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_inv, sq, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast norm_ne_zero_iff.2 h

theorem star_phaseOf_mul_self {c : ℂ} (h : c ≠ 0) : star (phaseOf c) * phaseOf c = 1 := by
  have h1 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  unfold phaseOf
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  calc ((‖c‖⁻¹ : ℝ) : ℂ) * c * (((‖c‖⁻¹ : ℝ) : ℂ) * star c) = ((‖c‖⁻¹ : ℝ) : ℂ) ^ 2 * (star c * c) := by ring
    _ = 1 := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_inv, ← mul_pow, inv_mul_cancel₀ h1, one_pow]

/-- The multiple of `w` whose `s`-th coordinate is nonnegative; if it vanishes, whose first nonzero coordinate along the list is positive. -/
noncomputable def signedVec (l : List ι) (s : ι) (w : ι → ℂ) : ι → ℂ := phaseOf (firstCoord w (s :: l)) • w

theorem signedVec_self (l : List ι) (s : ι) (w : ι → ℂ) : ∃ x : ℝ, 0 ≤ x ∧ signedVec l s w s = x := by
  unfold signedVec firstCoord
  rw [Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact ⟨0, le_rfl, by simp [h]⟩
  · exact ⟨_, norm_nonneg _, phaseOf_mul_self _⟩

theorem measurable_signedVec {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ι → ℂ} (h : ∀ i, Measurable fun ω => w ω i) (l : List ι) (s i : ι) :
    Measurable fun ω => signedVec l s (w ω) i := by
  classical
  have h1 : ∀ l : List ι, Measurable fun ω => firstCoord (w ω) l := fun l => by
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      have e : (fun ω => firstCoord (w ω) (j :: l)) = fun ω => if w ω j = 0 then firstCoord (w ω) l else w ω j := by
        funext ω; rw [firstCoord]
      rw [e]
      exact Measurable.ite ((h j) (measurableSet_singleton 0)) ih (h j)
  exact ((Complex.measurable_ofReal.comp (h1 _).norm.inv).mul (continuous_star.measurable.comp (h1 _))).mul (h i)

variable [Fintype ι] [DecidableEq ι]

/-! ### The unitary -/

/-- The levels and their projections, indexed by natural numbers. -/
noncomputable def levelN {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) : ℝ := if h : k < Fintype.card ι then hA.eigenvalues₀ ⟨k, h⟩ else 0

/-- The projection onto the level `k`. -/
noncomputable def levelProjN {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) : Matrix ι ι ℂ :=
  if h : k < Fintype.card ι then levelProj hA ⟨k, h⟩ else 0

omit [DecidableEq ι] in
/-- The index set in the order of the enumeration. -/
noncomputable def enumList (e : ι ≃ Fin (Fintype.card ι)) : List ι := (List.finRange (Fintype.card ι)).map e.symm

omit [DecidableEq ι] in
theorem mem_enumList (e : ι ≃ Fin (Fintype.card ι)) (s : ι) : s ∈ enumList e := List.mem_map.2 ⟨e s, List.mem_finRange _, e.symm_apply_apply s⟩

/-- The orthonormal eigenbasis given by ordered Gram-Schmidt, `k`-th vector for the `k`-th level. -/
noncomputable def levelVec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : ι → ℂ :=
  gsVec (levelProjN hA) (enumList e) k

theorem levelVec_spec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : ι ≃ Fin (Fintype.card ι)) :
    (∀ k : Fin (Fintype.card ι), A *ᵥ levelVec hA e k = ((hA.eigenvalues₀ k : ℝ) : ℂ) • levelVec hA e k) ∧
      ∀ i j : Fin (Fintype.card ι), braket (levelVec hA e i) (levelVec hA e j) = if i = j then 1 else 0 := by
  have h := gsVec_spec hA (N := Fintype.card ι) (lam := levelN hA) (P := levelProjN hA) (fun k hk => by
      simp only [levelN, levelProjN, hk, dite_true]; exact isSpectralProjection_levelProj hA ⟨k, hk⟩) (fun k hk => by
      simp only [levelProjN, hk, dite_true]
      rw [trace_levelProj]
      congr 1
      refine Finset.card_bij (fun j _ => (j : ℕ)) (fun j hj => ?_) (fun a _ b _ hab => Fin.ext hab) fun b hb => ?_
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, ?_⟩
        simp only [levelN, j.2, hk, dite_true]; exact (Finset.mem_filter.1 hj).2
      · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        have hb1 := Finset.mem_range.1 hb1
        simp only [levelN, hb1, hk, dite_true] at hb2
        exact ⟨⟨b, hb1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb2⟩, rfl⟩) (mem_enumList e) _ le_rfl
  refine ⟨fun k => ?_, fun i j => ?_⟩
  · have h1 := h.1 k k.2
    simp only [levelN, k.2, dite_true] at h1
    exact h1
  · exact (h.2 i i.2 j j.2).trans (by simp [Fin.ext_iff])

theorem measurable_levelVec {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) (i : ι) : Measurable fun ω => levelVec (hH ω) e k i := by
  refine measurable_gsVec (P := fun ω => levelProjN (hH ω)) (fun k => ?_) (enumList e) k i
  unfold levelProjN
  by_cases h : k < Fintype.card ι
  · simp only [h, dite_true]; exact measurable_levelProj hA hH _
  · simp only [h, dite_false]; exact measurable_const

section
variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ι → ℝ) (e : ι ≃ Fin (Fintype.card ι))

/-- `μ_s`: the eigenvalue of `A` with the rank of `d_s` in the increasing order. -/
noncomputable def matchedLevel (s : ι) : ℝ := hA.eigenvalues₀ (revRank d e s)

/-- The matrix whose column `s` is the eigenvector for `μ_s`, with the phase convention of lines 965-967, 973-975. -/
noncomputable def matchedU : Matrix ι ι ℂ := Matrix.of fun i s => signedVec (enumList e) s (levelVec hA e (revRank d e s)) i

theorem matchedU_mulVec_single (s : ι) :
    matchedU hA d e *ᵥ Pi.single s 1 = signedVec (enumList e) s (levelVec hA e (revRank d e s)) := by
  rw [mulVec_single_one]; rfl

theorem matchedU_mem_unitaryGroup : matchedU hA d e ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff']
  ext s s'
  have h : (star (matchedU hA d e) * matchedU hA d e) s s' = braket (signedVec (enumList e) s (levelVec hA e (revRank d e s)))
      (signedVec (enumList e) s' (levelVec hA e (revRank d e s'))) := rfl
  refine h.trans (Eq.trans ?_ (Matrix.one_apply (i := s) (j := s')).symm)
  unfold signedVec
  rw [braket_smul_left, braket_smul_right, (levelVec_spec hA e).2]
  by_cases hs : s = s'
  · subst hs
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, star_phaseOf_mul_self (firstCoord_ne_zero _ _)]
  · rw [ite_eq_right fun h => hs (revRank_injective d e h), ite_eq_right hs, mul_zero, mul_zero]

/-- `A U |s⟩ = μ_s U |s⟩`. -/
theorem mul_matchedU : A * matchedU hA d e = matchedU hA d e * diagonal fun s => ((matchedLevel hA d e s : ℝ) : ℂ) := by
  refine Matrix.ext_of_mulVec_single fun s => ?_
  rw [← mulVec_mulVec, matchedU_mulVec_single, ← mulVec_mulVec, diagonal_mulVec_single, mul_one, signedVec, mulVec_smul, (levelVec_spec hA e).1]
  have h : (Pi.single s ((matchedLevel hA d e s : ℝ) : ℂ) : ι → ℂ) = ((matchedLevel hA d e s : ℝ) : ℂ) • Pi.single s 1 := by
    ext i; simp [Pi.single_apply]
  rw [h, mulVec_smul, matchedU_mulVec_single, signedVec, smul_comm]; rfl

/-- `⟨s|U|s⟩ ≥ 0`. -/
theorem matchedU_diag_nonneg (s : ι) : ∃ x : ℝ, 0 ≤ x ∧ matchedU hA d e s s = x := signedVec_self _ _ _

/-- If the overlap `⟨s|U|s⟩` vanishes, the first nonzero coordinate of `U|s⟩` is positive (lines 974-975). -/
theorem matchedU_first_pos {s i : ι} (h0 : matchedU hA d e s s = 0) (hi : matchedU hA d e i s ≠ 0)
    (hb : ∀ j, e j < e i → matchedU hA d e j s = 0) : ∃ x : ℝ, 0 < x ∧ matchedU hA d e i s = x := by
  set w := levelVec hA e (revRank d e s) with hw
  have hU : ∀ j, matchedU hA d e j s = phaseOf (firstCoord w (s :: enumList e)) * w j := fun j => rfl
  have hp : phaseOf (firstCoord w (s :: enumList e)) ≠ 0 := fun h => by
    have := star_phaseOf_mul_self (firstCoord_ne_zero w (s :: enumList e))
    rw [h, mul_zero] at this; exact zero_ne_one this
  have hz : ∀ j, matchedU hA d e j s = 0 ↔ w j = 0 := fun j => by rw [hU, mul_eq_zero]; exact ⟨fun h => h.resolve_left hp, Or.inr⟩
  have hi' : w i ≠ 0 := fun h => hi ((hz i).2 h)
  have h1 : firstCoord w (s :: enumList e) = w i := by
    rw [firstCoord, ite_eq_left ((hz s).1 h0)]
    have h2 := List.take_append_drop (e i) (List.finRange (Fintype.card ι))
    have h3 : (List.finRange (Fintype.card ι)).drop (e i) = e i :: (List.finRange (Fintype.card ι)).drop (e i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]; simp
    refine firstCoord_eq (l₁ := ((List.finRange (Fintype.card ι)).take (e i)).map e.symm)
      (l₂ := ((List.finRange (Fintype.card ι)).drop (e i + 1)).map e.symm) hi' ?_ fun j hj => ?_
    · unfold enumList
      conv_lhs => rw [← h2, h3, List.map_append, List.map_cons, e.symm_apply_apply]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
      refine (hz _).1 (hb _ ?_)
      rw [e.apply_symm_apply]
      obtain ⟨a, ha, rfl⟩ := List.mem_take_iff_getElem.1 hk
      simp only [List.getElem_finRange, Fin.lt_def]
      simp at ha ⊢
      omega
  refine ⟨‖w i‖, norm_pos_iff.2 hi', ?_⟩
  rw [hU, h1, phaseOf_mul_self]

/-- `|μ_s - d_s| ≤ ‖A - diag(d)‖`: Weyl's inequality at the common rank. -/
theorem abs_matchedLevel_sub_le (s : ι) :
    |matchedLevel hA d e s - d s| ≤ (open scoped Matrix.Norms.L2Operator in ‖A - diagonal fun s => (d s : ℂ)‖) := by
  have h := abs_eigenvalues₀_sub_le hA (isHermitian_diagonal_ofReal d) (revRank d e s)
  rwa [eigenvalues₀_diagonal_revRank] at h

end

/-- The unitary is measurable if the matrix and the diagonal entries are. -/
theorem measurable_matchedU {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    {d : Ω → ι → ℝ} (hd : ∀ s, Measurable fun ω => d ω s) (e : ι ≃ Fin (Fintype.card ι)) : Measurable fun ω => matchedU (hH ω) (d ω) e := by
  classical
  refine Measurable.of_eval_matrix _ fun i s => ?_
  have h : (fun ω => matchedU (hH ω) (d ω) e i s) = fun ω => ∑ k : Fin (Fintype.card ι),
      if revRank (d ω) e s = k then signedVec (enumList e) s (levelVec (hH ω) e k) i else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (revRank (d ω) e s), ite_eq_left (Finset.mem_univ _)]; rfl
  rw [h]
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.ite ((measurable_revRank e hd s) (measurableSet_singleton k)) ?_ measurable_const
  exact measurable_signedVec (fun i => measurable_levelVec hA hH e k i) _ _ _

theorem measurable_matchedLevel {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ} (hA : Measurable A) (hH : ∀ ω, (A ω).IsHermitian)
    {d : Ω → ι → ℝ} (hd : ∀ s, Measurable fun ω => d ω s) (e : ι ≃ Fin (Fintype.card ι)) (s : ι) :
    Measurable fun ω => matchedLevel (hH ω) (d ω) e s := by
  classical
  have h : (fun ω => matchedLevel (hH ω) (d ω) e s) = fun ω => ∑ k : Fin (Fintype.card ι),
      if revRank (d ω) e s = k then (hH ω).eigenvalues₀ k else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (revRank (d ω) e s), ite_eq_left (Finset.mem_univ _)]; rfl
  rw [h]
  exact Finset.measurable_fun_sum _ fun k _ => Measurable.ite ((measurable_revRank e hd s) (measurableSet_singleton k))
    (measurable_eigenvalues₀ hA hH k) measurable_const

end SpinCorrelations

end
