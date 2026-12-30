module

public import SpinCorrelations.Lib.Rot.Chain
public import SpinCorrelations.Lib.Rot.Phase
public import SpinCorrelations.Lib.Rot.Decay
public import SpinCorrelations.Lib.Rot.Cover
public import SpinCorrelations.Lib.Matrix.EigenProj
public import SpinCorrelations.Lib.Prob.EffFieldLaw
public import SpinCorrelations.Lib.Prob.SimpleSpectrum
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.B1.DiagonalStructureOn_diagonalStructure

/-! The unitary `U = ∏ U_I` for a word family without bridges, built from a given `FibreRotation`: it is measurable,
diagonalizes `H_n`, satisfies the conclusions of DHH Theorem 1 with the events of (3.1), and its columns are the
eigenvectors up to phases. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} (F : WordFamily) (Φ : FibreRotation) {γ : ℝ}

open Classical in
/-- The coefficient of `V_I` in `H_n`: `γ^{|I|} w_{|I|} ξ_I` if the family has a word of this length, else `0`. -/
noncomputable def WordFamily.coef (γ : ℝ) (ω : Disorder n) (I : Interval n) : ℝ :=
  if ∃ j, F.j₀ ≤ j ∧ I.len = wordLen (F.size j) then γ ^ I.len * F.wordWt I.len * amplitude ω I else 0

theorem WordFamily.coef_mem (hγ : 0 ≤ γ) (ω : Disorder n) (I : Interval n) :
    0 ≤ F.coef γ ω I ∧ F.coef γ ω I ≤ γ ^ I.len := by
  have h1 := amplitude_mem ω I
  have h2 := F.wordWt_pos I.len
  have h3 := F.wordWt_le_one I.len
  have h4 : 0 ≤ γ ^ I.len := by positivity
  unfold WordFamily.coef
  split_ifs
  · refine ⟨mul_nonneg (mul_nonneg h4 h2.le) h1.1, ?_⟩
    rw [mul_assoc]
    exact mul_le_of_le_one_right h4 (mul_le_one₀ h3 h1.1 h1.2)
  · exact ⟨le_rfl, h4⟩

theorem WordFamily.measurable_coef (γ : ℝ) (I : Interval n) :
    Measurable fun ω : Disorder n => F.coef γ ω I := by
  unfold WordFamily.coef
  split_ifs
  · exact (measurable_amplitude I).const_mul _
  · exact measurable_const

theorem wordVAt_congr {m m' a : ℕ} (h : a + wordLen m ≤ n) (h' : a + wordLen m' ≤ n) (e : m = m') :
    wordVAt n m a h = wordVAt n m' a h' := by subst e; rfl

theorem WordFamily.wordPart_coef (γ : ℝ) (ω : Disorder n) (I : Interval n) :
    ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.wordSum I.len) =
      wordPart (F.coef γ ω) I := by
  by_cases hj : ∃ j, F.j₀ ≤ j ∧ I.len = wordLen (F.size j)
  · obtain ⟨j, hj0, hl⟩ := id hj
    have hI : I.IsWordLength := ⟨_, F.size_ge j hj0, hl⟩
    simp only [wordPart, hI, dite_true, WordFamily.coef, hj, if_true]
    congr 1
    rw [F.wordSum_eq hj0 hl]
    exact (placeAt_wordTerm hl I.first_add_len_le).trans (wordVAt_congr _ _ (I.wordSize_eq hI hl).symm)
  · rw [F.wordSum_eq_zero hj]
    have : F.coef γ ω I = 0 := by simp [WordFamily.coef, hj]
    unfold wordPart
    split_ifs
    · rw [this]; simp [Interval.place, placeAt_zero]
    · simp [Interval.place, placeAt_zero]

/-- The Hamiltonian of a family without bridges is `H_cl + ∑_I t_I V_I`. -/
theorem WordFamily.hamiltonian_eq_wordPart (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (γ : ℝ) (ω : Disorder n) :
    hamiltonian F.toW γ ω = clOp γ ω + ∑ I, wordPart (F.coef γ ω) I := by
  rw [F.hamiltonian_eq_of_bridgeWt hb]
  exact congrArg _ (Finset.sum_congr rfl fun I _ => F.wordPart_coef γ ω I)

/-- The rotations of the family. -/
noncomputable def WordFamily.rotation (γ : ℝ) (ω : Disorder n) : RotationSystem n :=
  chainRotation Φ γ ω (F.coef γ ω)

/-- Diagonal terms after the rotation: the Ising part and the shifts of the levels of the words. -/
noncomputable def WordFamily.diagPart (γ : ℝ) (I : Interval n) (ω : Disorder n) : Op n :=
  ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (clW I.len) + shiftPart Φ γ ω (F.coef γ ω) I

/-- For a family without bridges `U† H_n U` is diagonal, with the explicit diagonal form (lines 1014-1038). -/
theorem WordFamily.conj_hamiltonian (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 ≤ γ) (ω : Disorder n) :
    ((F.rotation Φ γ ω).total)ᴴ * hamiltonian F.toW γ ω * (F.rotation Φ γ ω).total =
      ∑ x, (field ω x : ℂ) • pauliZ x + ∑ I, F.diagPart Φ γ I ω := by
  rw [F.hamiltonian_eq_wordPart hb]
  refine (conj_total_chainRotation Φ fun I => (F.coef_mem hγ ω I).1).trans ?_
  simp only [WordFamily.diagPart, Finset.sum_add_distrib]
  rw [← add_assoc]
  rfl

theorem norm_clW_rot_le : ∀ ℓ, ‖clW ℓ‖ ≤ 1
  | 0 => by simp [clW]
  | 1 => norm_pauliZ_rot_le _
  | 2 => (norm_mul_le _ _).trans (mul_le_one₀ (norm_pauliZ_rot_le _) (norm_nonneg _) (norm_pauliZ_rot_le _))
  | _ + 3 => by simp [clW]

theorem clW_eq_zero {I : Interval n} (h : I.IsWordLength) : clW I.len = 0 := by
  obtain ⟨m, hm, hl⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, I.len = k + 3 := ⟨I.len - 3, by unfold wordLen at hl; omega⟩
  rw [hk]; rfl

theorem WordFamily.diagPart_properties (hγ : 0 ≤ γ) (I : Interval n) (ω : Disorder n) :
    (F.diagPart Φ γ I ω).IsDiag ∧ (F.diagPart Φ γ I ω).IsHermitian ∧
      SupportedIn I.sites (F.diagPart Φ γ I ω) ∧ ‖F.diagPart Φ γ I ω‖ ≤ γ ^ I.len := by
  obtain ⟨h1, h2, h3, h4⟩ := shiftPart_properties Φ (γ := γ) (ω := ω) (fun J => (F.coef_mem hγ ω J).1) I
  obtain ⟨d, hd⟩ := clW_isDiagonal I.len
  have hp : I.place (clW I.len) = diagonal fun σ => (d (window I.first I.first_add_len_le σ) : ℂ) := by
    rw [hd]; exact placeAt_diagonal (h := I.first_add_len_le) fun σ => (d σ : ℂ)
  have hH : (I.place (clW I.len)).IsHermitian := by
    rw [hp]; exact isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  refine ⟨?_, (isHermitian_ofReal_smul hH _).add h2, ?_, ?_⟩
  · refine IsDiag.add (IsDiag.smul _ ?_) h1
    rw [hp]; exact isDiag_diagonal _
  · refine SupportedIn.add (SupportedIn.smul _ ?_) h3
    rw [I.sites_eq_block]; exact supportedIn_placeAt _ _
  · by_cases h : I.IsWordLength
    · rw [WordFamily.diagPart, clW_eq_zero h]
      simp only [Interval.place, placeAt_zero, smul_zero, zero_add]
      exact h4.trans (F.coef_mem hγ ω I).2
    · have : shiftPart Φ γ ω (F.coef γ ω) I = 0 := by simp [shiftPart, h]
      rw [WordFamily.diagPart, this, add_zero, norm_smul, Complex.norm_real, Interval.place, norm_placeAt,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (amplitude_mem ω I).1)]
      have := amplitude_mem ω I
      have h5 : 0 ≤ γ ^ I.len := by positivity
      calc _ ≤ γ ^ I.len * 1 * 1 := by gcongr; exacts [this.2, norm_clW_rot_le _]
        _ = _ := by ring

theorem measurable_wordAt {Ω : Type*} [MeasurableSpace Ω] {m a : ℕ} (h : a + wordLen m ≤ n)
    {A : Ω → Matrix (SignVec m) (SignVec m) ℂ} (hA : Measurable A) :
    Measurable fun ω => wordAt n m a h (A ω) := by
  have h1 : Measurable fun ω => wordOp (A ω) :=
    measurable_matMul (measurable_matMul measurable_const hA) measurable_const
  refine measurable_pi_iff.2 fun σ => measurable_pi_iff.2 fun τ => ?_
  simp only [wordAt, placeAt]
  split_ifs
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp h1)
  · exact measurable_const

theorem WordFamily.measurable_rotation (γ : ℝ) (I : Interval n) :
    Measurable fun ω : Disorder n => (F.rotation Φ γ ω).U I := by
  by_cases h : I.IsWordLength
  · simp only [WordFamily.rotation, chainRotation_U _ _ _ _ h, rotAt]
    refine measurable_matAdd measurable_const (measurable_wordAt _ (measurable_matSub ?_ measurable_const))
    exact (Φ.meas _ (I.eight_le_wordSize h)).comp
      ((measurable_pi_iff.2 fun j => measurable_effField γ _ _ (I.first_add_wordSize_le h) j).prodMk (F.measurable_coef γ I))
  · simp only [(F.rotation Φ γ _).trivial I h]; exact measurable_const

theorem measurable_clOp (γ : ℝ) : Measurable fun ω : Disorder n => clOp γ ω := by
  refine measurable_matAdd (measurable_matrix_sum _ fun x _ => ?_) (measurable_matrix_sum _ fun I _ => ?_)
  · exact measurable_matSmul (Complex.measurable_ofReal.comp (measurable_field x)) measurable_const
  · exact measurable_matSmul (Complex.measurable_ofReal.comp ((measurable_amplitude I).const_mul _)) measurable_const

theorem WordFamily.measurable_diagPart (hγ : 0 ≤ γ) (I : Interval n) :
    Measurable (F.diagPart (n := n) Φ γ I) := by
  refine measurable_matAdd (measurable_matSmul
    (Complex.measurable_ofReal.comp ((measurable_amplitude I).const_mul _)) measurable_const) ?_
  have e : (fun ω : Disorder n => shiftPart Φ γ ω (F.coef γ ω) I) = fun ω =>
      ((F.rotation Φ γ ω).U I)ᴴ * (clOp γ ω + wordPart (F.coef γ ω) I) * (F.rotation Φ γ ω).U I - clOp γ ω := by
    funext ω
    rw [WordFamily.rotation, chainRotation_conj Φ fun J => (F.coef_mem hγ ω J).1, add_sub_cancel_left]
  have hU := F.measurable_rotation Φ γ I
  have hW : Measurable fun ω : Disorder n => wordPart (F.coef γ ω) I := by
    unfold wordPart
    split_ifs
    · exact measurable_matSmul (Complex.measurable_ofReal.comp (F.measurable_coef γ I)) measurable_const
    · exact measurable_const
  rw [e]
  exact measurable_matSub (measurable_matMul (measurable_matMul (measurable_matrix_conjTranspose hU)
    (measurable_matAdd (measurable_clOp γ) hW)) hU) (measurable_clOp γ)

theorem WordFamily.rotation_near (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (ω : Disorder n) (I : Interval n)
    (hI : ω ∉ badEvent γ I) (h : I.IsWordLength) :
    ‖(F.rotation Φ γ ω).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3) :=
  norm_chainRotation_sub_one_le Φ hγ hγ8 (F.coef_mem hγ.le ω) hI h

/-- `U` is a measurable unitary that diagonalizes `H_n` for every realization. -/
theorem WordFamily.isMeasurableDiagonalization (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 ≤ γ) :
    IsMeasurableDiagonalization F.toW γ fun ω : Disorder n => (F.rotation Φ γ ω).total where
  measurable := RotationSystem.measurable_prodOn (F.measurable_rotation Φ γ) _
  unitary ω := (F.rotation Φ γ ω).prodOn_unitary _
  isDiag := Filter.Eventually.of_forall fun ω => by
    rw [F.conj_hamiltonian Φ hb hγ]
    exact IsDiag.add (isDiag_sum fun x _ => (isDiag_pauliZ x).smul _)
      (isDiag_sum fun I _ => (F.diagPart_properties Φ hγ I ω).1)

/-- Conclusion (iii) with the printed bounds, for a family without bridges. -/
theorem WordFamily.diagonalStructureOn (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ1 : γ < 1) :
    DiagonalStructureOn F.toW γ (Set.Ioo 0 1) (1 - γ)⁻¹ (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ)))
      (badEvent γ) fun ω : Disorder n => (F.rotation Φ γ ω).total :=
  diagonalStructureOn_of_diagonal_form hγ hγ1 _ (F.measurable_diagPart Φ hγ.le)
    (fun I ω => (F.diagPart_properties Φ hγ.le I ω).1) (fun I ω => (F.diagPart_properties Φ hγ.le I ω).2.1)
    (fun I ω => (F.diagPart_properties Φ hγ.le I ω).2.2.1) (fun I ω => (F.diagPart_properties Φ hγ.le I ω).2.2.2)
    (Filter.Eventually.of_forall fun ω => F.conj_hamiltonian Φ hb hγ.le ω)

/-- All conclusions of DHH Theorem 1 for a family without bridges, with `c = 1/6`, `C = 2.001` and the events (3.1). -/
theorem WordFamily.dhhConclusionsFor (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {α : ℝ}
    (hα1 : α < 1) : DHHConclusionsFor F.toW γ α (1 / 6) 2.001 (badEvent γ)
      fun ω : Disorder n => (F.rotation Φ γ ω).total where
  diagonalizes := F.isMeasurableDiagonalization Φ hb hγ.le
  cover := ⟨measurableSet_badEvent γ, prob_badEvent_le hγ hγ8 hα1⟩
  locality := RotationSystem.conjugationLocality hγ hγ8 (F.rotation_near Φ hγ hγ8)
  locality_measurable := RotationSystem.conjugationLocalityMeasurable hγ hγ8
    (fun I => disorderSigma_le _ _ (measurableSet_badEvent γ I)) (F.measurable_rotation Φ γ) (F.rotation_near Φ hγ hγ8)
  diagonal := (F.diagonalStructureOn Φ hb hγ (by linarith)).diagonalStructure ⟨by norm_num, by norm_num⟩
    (constants_iii_le hγ hγ8).2.2.1 (constants_iii_le hγ hγ8).2.2.2

/-- Almost surely every unit eigenvector of `H_n` is a phase times some `U|σ⟩` (lines 1125-1126), for a given
`FibreRotation`. -/
theorem WordFamily.ae_eigenvectorsRotated (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (hγ : 0 ≤ γ) :
    ∀ᵐ ω ∂disorderMeasure n, EigenvectorsRotated (hamiltonian F.toW γ ω) (F.rotation Φ γ ω) := by
  filter_upwards [ae_hasSimpleSpectrum_aux F.toW γ n, (F.isMeasurableDiagonalization Φ hb hγ).isDiag] with ω hs hd v hv hE
  exact exists_eq_smul_mulVec_ket hs ((F.rotation Φ γ ω).prodOn_unitary _) hd hv hE

end SpinCorrelations
