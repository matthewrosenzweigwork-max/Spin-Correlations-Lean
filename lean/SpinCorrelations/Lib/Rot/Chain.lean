module

public import SpinCorrelations.Lib.Rot.Energy
public import SpinCorrelations.Lib.Rot.Diagonal
public import SpinCorrelations.Lib.Rot.Meas
public import SpinCorrelations.Lib.Chain.RotAt
public import SpinCorrelations.Definitions
public import SpinCorrelations.Lib.Prob.BadEvent

/-! The rotations of Section 3 on the chain, from a rotation of the word space `𝓚_m` for every `m`, and the Hamiltonian after
all rotations. The interaction is any word family without bridges, so that the main family and the fast family at `λ = 0` are
treated together. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Helper: the rotation `U_I` on `𝓚_m`, as a function of `v` and `t`. The fields are the properties proved in
lines 960-975 (unitary, eigenvectors, measurable), lines 977-1000 (`|μ_s - s·v| ≤ t`) and lines 1001-1005 (the bound off the bad event); see `wordRotation`. -/
structure FibreRotation where
  /-- The unitary. -/
  u : ∀ m : ℕ, (Fin m → ℝ) → ℝ → Matrix (SignVec m) (SignVec m) ℂ
  /-- The eigenvalue `μ_s`. -/
  mu : ∀ m : ℕ, (Fin m → ℝ) → ℝ → SignVec m → ℝ
  mem : ∀ m v t, u m v t ∈ unitaryGroup (SignVec m) ℂ
  eig : ∀ m v t, 8 ≤ m → 0 ≤ t → opK v t * u m v t = u m v t * diagonal fun s => (mu m v t s : ℂ)
  mu_sub : ∀ m v t s, 8 ≤ m → 0 ≤ t → |mu m v t s - signDot s v| ≤ t
  meas : ∀ m, 8 ≤ m → Measurable fun p : (Fin m → ℝ) × ℝ => u m p.1 p.2
  near : ∀ (γ : ℝ) m v t, 0 < γ → γ ≤ 1 / 8 → 8 ≤ m → 0 ≤ t → t ≤ γ ^ wordLen m →
    γ ^ ((wordLen m : ℝ) / 2) ≤ gap (diagonal fun s : SignVec m => (signDot s v : ℂ)) →
      ‖u m v t - 1‖ ≤ 3 * γ ^ ((wordLen m : ℝ) / 3)

variable {n : ℕ}

/-- The size of the words on a word interval. -/
noncomputable def Interval.wordSize (I : Interval n) (h : I.IsWordLength) : ℕ := h.choose

theorem Interval.eight_le_wordSize (I : Interval n) (h : I.IsWordLength) : 8 ≤ I.wordSize h := h.choose_spec.1

theorem Interval.len_eq_wordSize (I : Interval n) (h : I.IsWordLength) : I.len = wordLen (I.wordSize h) :=
  h.choose_spec.2

theorem Interval.sites_eq_block_wordSize (I : Interval n) (h : I.IsWordLength) :
    I.sites = block n I.first (wordLen (I.wordSize h)) := by
  rw [I.sites_eq_block, I.len_eq_wordSize h]

theorem Interval.first_add_wordSize_le (I : Interval n) (h : I.IsWordLength) :
    (I.first : ℕ) + wordLen (I.wordSize h) ≤ n := I.len_eq_wordSize h ▸ I.first_add_len_le

theorem Interval.wordSize_eq (I : Interval n) (h : I.IsWordLength) {m : ℕ} (hm : I.len = wordLen m) :
    I.wordSize h = m := by
  have := I.len_eq_wordSize h
  unfold wordLen at *; omega

theorem Interval.ne_places {I J : Interval n} (hI : I.IsWordLength) (hJ : J.IsWordLength) (h : I ≠ J) :
    ¬(I.wordSize hI = J.wordSize hJ ∧ (I.first : ℕ) = J.first) := fun ⟨h1, h2⟩ =>
  h (Interval.ext_first_len h2 (by rw [I.len_eq_wordSize hI, J.len_eq_wordSize hJ, h1]))

open Classical in
/-- The rotations on the chain for one realization; `t I` is the coefficient of `V_I`. -/
noncomputable def chainRotation (Φ : FibreRotation) (γ : ℝ) (ω : Disorder n) (t : Interval n → ℝ) :
    RotationSystem n where
  U I := if h : I.IsWordLength then
    rotAt n (I.wordSize h) I.first (I.first_add_wordSize_le h)
      (Φ.u _ (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (t I)) else 1
  occ I σ := ∃ h : I.IsWordLength, HasWord (I.wordSize h) I.first (I.first_add_wordSize_le h) σ
  unitary I := by
    split_ifs with h
    · exact rotAt_mem_unitaryGroup (Φ.mem _ _ _)
    · exact one_mem _
  supported I := by
    split_ifs with h
    · rw [I.sites_eq_block_wordSize h]; exact supportedIn_rotAt _
    · exact SupportedIn.one
  overlap I J hIJ hd := by
    by_cases hI : I.IsWordLength
    · by_cases hJ : J.IsWordLength
      · simp only [hI, hJ, dite_true]
        rw [I.sites_eq_block_wordSize hI, J.sites_eq_block_wordSize hJ] at hd
        exact rotAt_sub_one_mul_eq_zero _ (Interval.ne_places hI hJ hIJ) hd _
      · simp [hJ]
    · simp [hI]
  trivial I h := by simp [h]
  occ_wordLength I σ h := h.1
  fix I σ h := by
    split_ifs with h'
    · exact rotAt_mulVec_ket _ fun hw => h ⟨h', hw⟩
    · exact one_mulVec _
  occ_disjoint σ I J := by
    rintro ⟨hI, h1⟩ ⟨hJ, h2⟩ hne
    by_contra hd
    rw [I.sites_eq_block_wordSize hI, J.sites_eq_block_wordSize hJ] at hd
    exact Interval.ne_places hI hJ hne (h1.unique h2 hd)

theorem chainRotation_U (Φ : FibreRotation) (γ : ℝ) (ω : Disorder n) (t : Interval n → ℝ) {I : Interval n}
    (h : I.IsWordLength) : (chainRotation Φ γ ω t).U I =
      rotAt n (I.wordSize h) I.first (I.first_add_wordSize_le h)
        (Φ.u _ (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (t I)) := by
  simp [chainRotation, h]

/-- Lines 937-944: for `|I| = k_m`, `m ≥ 8`, the length determines `m` and `B_I` is the event that the gap of
`diag_s(s·v)` is below `γ^{k_m/2}`; for all other lengths `B_I` is empty; `𝓡` is the union of the `I` for which `B_I` occurs. -/
theorem badEvent_spec (γ : ℝ) (I : Interval n) :
    (∀ (m : ℕ) (h : I.len = wordLen m), 8 ≤ m → badEvent γ I = {ω | gap (diagonal fun s : SignVec m =>
        (signDot s (effField γ ω m I.first (h ▸ I.first_add_len_le)) : ℂ)) < γ ^ ((wordLen m : ℝ) / 2)}) ∧
      (¬I.IsWordLength → badEvent γ I = ∅) ∧
        ∀ (ω : Disorder n) (x : Fin n), x ∈ coveredSites (badEvent γ) ω ↔
          ∃ I : Interval n, ω ∈ badEvent γ I ∧ x ∈ I.sites := by
  refine ⟨fun m h hm => ?_, fun h => ?_, fun ω x => ?_⟩
  · ext ω
    constructor
    · rintro ⟨m', h', _, hg⟩
      obtain rfl : m = m' := by unfold wordLen at h h'; omega
      exact hg
    · exact fun hg => ⟨m, h, hm, hg⟩
  · ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, hl, hm, _⟩
    exact h ⟨m, hm, hl⟩
  · simp [coveredSites]

/-- Part of lines 1001-1005: the passage from `𝓚_m` to the chain. Off the bad event of `I` the rotation is within
`3 γ^{|I|/3}` of the identity, given the bound on `𝓚_m`, which is the field `near`. -/
theorem norm_chainRotation_sub_one_le (Φ : FibreRotation) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    {ω : Disorder n} {t : Interval n → ℝ} (ht : ∀ I, 0 ≤ t I ∧ t I ≤ γ ^ I.len) {I : Interval n}
    (hI : ω ∉ badEvent γ I) (h : I.IsWordLength) :
    ‖(chainRotation Φ γ ω t).U I - 1‖ ≤ 3 * γ ^ ((I.len : ℝ) / 3) := by
  rw [chainRotation_U Φ γ ω t h]
  refine (norm_rotAt_sub_one_le _).trans ?_
  have hl := I.len_eq_wordSize h
  have h1 : γ ^ ((wordLen (I.wordSize h) : ℝ) / 2) ≤ gap (diagonal fun s : SignVec (I.wordSize h) =>
      (signDot s (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) : ℂ)) :=
    not_lt.1 fun hlt => hI ⟨_, hl, I.eight_le_wordSize h, hlt⟩
  have h2 := Φ.near γ _ _ (t I) hγ hγ8 (I.eight_le_wordSize h) (ht I).1 (hl ▸ (ht I).2) h1
  rwa [← hl] at h2

open Classical in
/-- The term `t_I V_I` of a word interval. -/
noncomputable def wordPart (t : Interval n → ℝ) (I : Interval n) : Op n := if h : I.IsWordLength then
  (t I : ℂ) • wordVAt n (I.wordSize h) I.first (I.first_add_wordSize_le h) else 0

open Classical in
/-- The diagonal term `∑_s (μ_s - s·v) |s⟩⟨s|` that replaces `t_I V_I` after the rotation. -/
noncomputable def shiftPart (Φ : FibreRotation) (γ : ℝ) (ω : Disorder n) (t : Interval n → ℝ) (I : Interval n) :
    Op n := if h : I.IsWordLength then
  wordAt n (I.wordSize h) I.first (I.first_add_wordSize_le h) (diagonal fun s =>
    ((Φ.mu _ (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (t I) s -
      signDot s (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) : ℝ) : ℂ)) else 0

variable (Φ : FibreRotation) {γ : ℝ} {ω : Disorder n} {t : Interval n → ℝ}

theorem chainRotation_conj (ht : ∀ I, 0 ≤ t I) (I : Interval n) :
    ((chainRotation Φ γ ω t).U I)ᴴ * (clOp γ ω + wordPart t I) * (chainRotation Φ γ ω t).U I =
      clOp γ ω + shiftPart Φ γ ω t I := by
  by_cases h : I.IsWordLength
  · rw [chainRotation_U Φ γ ω t h]
    simp only [wordPart, shiftPart, h, dite_true]
    exact rotAt_conj_clOp (Φ.mem _ _ _) γ ω (Φ.eig _ _ _ (I.eight_le_wordSize h) (ht I))
  · simp [wordPart, shiftPart, h, (chainRotation Φ γ ω t).trivial I h]

/-- The identity of lines 1014-1038 on the chain, for a given `FibreRotation`: `U† (H_cl + ∑ t_I V_I) U = H_cl + ∑_I (shift of I)`, for one realization. -/
theorem conj_total_chainRotation (ht : ∀ I, 0 ≤ t I) :
    ((chainRotation Φ γ ω t).total)ᴴ * (clOp γ ω + ∑ I, wordPart t I) * (chainRotation Φ γ ω t).total =
      clOp γ ω + ∑ I, shiftPart Φ γ ω t I := by
  refine ((chainRotation Φ γ ω t).conj_total_hamiltonian (chainRotation_conj Φ ht) ?_ ?_).1
  all_goals
    intro I J hIJ
    by_cases hJ : J.IsWordLength
    · rw [chainRotation_U Φ γ ω t hJ]
      by_cases hI : I.IsWordLength
      · simp only [wordPart, shiftPart, hI, dite_true]
        first
          | exact (commute_rotAt_wordAt (Interval.ne_places hJ hI hIJ.symm) _ _).smul_right _
          | exact commute_rotAt_wordAt (Interval.ne_places hJ hI hIJ.symm) _ _
      · simp [wordPart, shiftPart, hI]
    · rw [(chainRotation Φ γ ω t).trivial J hJ]; exact Commute.one_left _

theorem shiftPart_properties (ht : ∀ I, 0 ≤ t I) (I : Interval n) :
    (shiftPart Φ γ ω t I).IsDiag ∧ (shiftPart Φ γ ω t I).IsHermitian ∧
      SupportedIn I.sites (shiftPart Φ γ ω t I) ∧ ‖shiftPart Φ γ ω t I‖ ≤ t I := by
  by_cases h : I.IsWordLength
  · simp only [shiftPart, h, dite_true]
    obtain ⟨⟨d, hd⟩, h1, h2, h3⟩ := wordAt_diagonal_properties (h := I.first_add_wordSize_le h) (ht I)
      fun s => Φ.mu_sub _ (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (t I) s
        (I.eight_le_wordSize h) (ht I)
    refine ⟨?_, h1, ?_, h3⟩
    · rw [hd]; exact isDiag_diagonal _
    · rw [I.sites_eq_block_wordSize h]; exact h2
  · simp only [shiftPart, h, dite_false]
    exact ⟨isDiag_zero, isHermitian_zero, SupportedIn.zero, by simpa using ht I⟩

end SpinCorrelations
