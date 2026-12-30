module

public import SpinCorrelations.Lib.Rot.System
public import SpinCorrelations.Lib.Matrix.PQBasis
public import SpinCorrelations.Definitions

/-! Covariances in the vectors `U|σ⟩`: they vanish if no word of `σ` meets both supports, and undoing one rotation
changes them by at most `6 ‖U_I - 1‖`. -/

@[expose] public section

namespace SpinCorrelations

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

section Change

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_expectation_rot_sub_le {ψ φ : ι → ℂ} (hψ : braket ψ ψ = 1) (hφ : braket φ φ = 1)
    (O : Matrix ι ι ℂ) : ‖braket ψ (O *ᵥ ψ) - braket φ (O *ᵥ φ)‖ ≤
      2 * ‖O‖ * ‖(toLp 2 (ψ - φ) : EuclideanSpace ℂ ι)‖ := by
  have e : braket ψ (O *ᵥ ψ) - braket φ (O *ᵥ φ) =
      braket ψ (O *ᵥ (ψ - φ)) + braket (ψ - φ) (O *ᵥ φ) := by
    simp only [braket, mulVec_sub, dotProduct_sub, star_sub, sub_dotProduct]; ring
  have h1 := norm_braket_mulVec_le ψ (ψ - φ) O
  have h2 := norm_braket_mulVec_le (ψ - φ) φ O
  rw [norm_toLp_of_unit hψ] at h1
  rw [norm_toLp_of_unit hφ] at h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Lines 1135-1141: replacing a unit vector `ψ` by a unit vector `φ` changes the covariance of two
contractions by at most `6 ‖ψ - φ‖`. -/
theorem norm_cov_sub_cov_le {ψ φ : ι → ℂ} (hψ : braket ψ ψ = 1) (hφ : braket φ φ = 1)
    {A B : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖cov ψ A B - cov φ A B‖ ≤ 6 * ‖(toLp 2 (ψ - φ) : EuclideanSpace ℂ ι)‖ := by
  set δ := ‖(toLp 2 (ψ - φ) : EuclideanSpace ℂ ι)‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hAB : ‖A * B‖ ≤ 1 :=
    (norm_mul_le A B).trans ((mul_le_mul hA hB (norm_nonneg B) zero_le_one).trans_eq (one_mul 1))
  have key {O : Matrix ι ι ℂ} (hO : ‖O‖ ≤ 1) :
      ‖braket ψ (O *ᵥ ψ) - braket φ (O *ᵥ φ)‖ ≤ 2 * δ := by
    refine (norm_expectation_rot_sub_le hψ hφ O).trans ?_
    nlinarith
  have e : cov ψ A B - cov φ A B = (braket ψ ((A * B) *ᵥ ψ) - braket φ ((A * B) *ᵥ φ)) -
      (braket ψ (A *ᵥ ψ) * (braket ψ (B *ᵥ ψ) - braket φ (B *ᵥ φ)) +
        (braket ψ (A *ᵥ ψ) - braket φ (A *ᵥ φ)) * braket φ (B *ᵥ φ)) := by
    simp only [cov]; ring
  have h1 : ‖braket ψ (A *ᵥ ψ) * (braket ψ (B *ᵥ ψ) - braket φ (B *ᵥ φ))‖ ≤ 1 * (2 * δ) := by
    rw [norm_mul]
    exact mul_le_mul ((norm_braket_le_of_unit hψ A).trans hA) (key hB) (norm_nonneg _) zero_le_one
  have h2 : ‖(braket ψ (A *ᵥ ψ) - braket φ (A *ᵥ φ)) * braket φ (B *ᵥ φ)‖ ≤ (2 * δ) * 1 := by
    rw [norm_mul]
    exact mul_le_mul (key hA) ((norm_braket_le_of_unit hφ B).trans hB) (norm_nonneg _)
      (by positivity)
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (key hAB) ((norm_add_le _ _).trans
    (add_le_add h1 h2))).trans_eq (by ring))

/-- The unitary image of a unit vector is a unit vector. -/
theorem braket_mulVec_self {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (φ ψ : ι → ℂ) :
    braket (U *ᵥ φ) (U *ᵥ ψ) = braket φ ψ := by
  simp [braket, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU]

theorem braket_ket_mulVec (σ : ι) (A : Matrix ι ι ℂ) : braket (ket σ) (A *ᵥ ket σ) = A σ σ := by
  simp [braket, ket]

end Change

variable {n : ℕ} {S T : Finset (Fin n)} {A B : Op n}

/-- Operators with disjoint supports have covariance zero in every configuration. -/
theorem cov_ket_eq_zero_of_disjoint (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (σ : Config n) : cov (ket σ) A B = 0 := by
  rw [cov, braket_ket_mulVec, braket_ket_mulVec, braket_ket_mulVec, Matrix.mul_apply,
    Finset.sum_eq_single σ, sub_self]
  · intro ρ _ hρ
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hρ
    by_cases h : x ∈ S
    · rw [hB.apply_eq_zero (Finset.disjoint_left.1 hST h) hx, mul_zero]
    · rw [hA.apply_eq_zero h (Ne.symm hx), zero_mul]
  · simp

namespace RotationSystem

variable (R : RotationSystem n)

/-- Part of lines 1127-1130: the words of `σ` are pairwise disjoint and the rotation on each acts on its own interval;
if none of the rotated words (index set `s`) meets both supports, then `Cov(A,B) = 0`. The factorization of
`∏_{I ∈ s} U_I|σ⟩` enters in the form in which it is used: the words meeting `S` on one side, all the others on the other. -/
theorem cov_prodOn_eq_zero (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (s : Finset (Interval n)) (σ : Config n)
    (h : ∀ I ∈ s, R.occ I σ → Disjoint I.sites S ∨ Disjoint I.sites T) :
    cov (R.prodOn s *ᵥ ket σ) A B = 0 := by
  classical
  rw [R.prodOn_mulVec_ket]
  set s' := s.filter fun I => R.occ I σ
  set s₁ := s'.filter fun I => ¬Disjoint I.sites S
  set s₂ := s'.filter fun I => Disjoint I.sites S
  have hs₁ : ∀ I ∈ s₁, R.occ I σ ∧ ¬Disjoint I.sites S ∧ Disjoint I.sites T := by
    intro I hI
    simp only [s₁, s', Finset.mem_filter] at hI
    exact ⟨hI.1.2, hI.2, (h I hI.1.1 hI.1.2).resolve_left hI.2⟩
  have hs₂ : ∀ I ∈ s₂, R.occ I σ ∧ Disjoint I.sites S := by
    intro I hI
    simp only [s₂, s', Finset.mem_filter] at hI
    exact ⟨hI.1.2, hI.2⟩
  have hd : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    exact fun I h1 h2 => (hs₁ I h1).2.1 (hs₂ I h2).2
  have hu : s' = s₁ ∪ s₂ := by
    rw [Finset.union_comm]; exact (Finset.filter_union_filter_not_eq _ _).symm
  rw [cov_mulVec (R.prodOn_mul_conjTranspose s')]
  have eA : (R.prodOn s')ᴴ * A * R.prodOn s' = (R.prodOn s₁)ᴴ * A * R.prodOn s₁ := by
    rw [hu, Finset.union_comm, R.prodOn_union hd.symm, conjTranspose_mul]
    calc _ = (R.prodOn s₁)ᴴ * ((R.prodOn s₂)ᴴ * A * R.prodOn s₂) * R.prodOn s₁ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [R.conj_prodOn_of_disjoint hA fun I hI => (hs₂ I hI).2]
  have eB : (R.prodOn s')ᴴ * B * R.prodOn s' = (R.prodOn s₂)ᴴ * B * R.prodOn s₂ := by
    rw [hu, R.prodOn_union hd, conjTranspose_mul]
    calc _ = (R.prodOn s₂)ᴴ * ((R.prodOn s₁)ᴴ * B * R.prodOn s₁) * R.prodOn s₂ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [R.conj_prodOn_of_disjoint hB fun I hI => (hs₁ I hI).2.2]
  rw [eA, eB]
  have supp {s : Finset (Interval n)} {S : Finset (Fin n)} {O : Op n} (hO : SupportedIn S O) :
      SupportedIn (S ∪ s.biUnion Interval.sites) ((R.prodOn s)ᴴ * O * R.prodOn s) := by
    have hp : SupportedIn (S ∪ s.biUnion Interval.sites) (R.prodOn s) :=
      R.prodOn_supported fun I hI =>
        (Finset.subset_biUnion_of_mem Interval.sites hI).trans Finset.subset_union_right
    exact (hp.conjTranspose.mul (hO.mono Finset.subset_union_left)).mul hp
  refine cov_ket_eq_zero_of_disjoint ?_ (supp hA) (supp hB) σ
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨hST, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_biUnion_right]
    exact fun I hI => (hs₂ I hI).2.symm
  · rw [Finset.disjoint_biUnion_left]
    exact fun I hI => (hs₁ I hI).2.2
  · rw [Finset.disjoint_biUnion_left]
    intro I hI
    rw [Finset.disjoint_biUnion_right]
    intro J hJ
    exact R.occ_disjoint σ I J (hs₁ I hI).1 (hs₂ J hJ).1 fun e =>
      (hs₁ I hI).2.1 (e ▸ (hs₂ J hJ).2)

theorem braket_prodOn_ket (s : Finset (Interval n)) (σ : Config n) :
    braket (R.prodOn s *ᵥ ket σ) (R.prodOn s *ᵥ ket σ) = 1 := by
  rw [braket_mulVec_self (R.prodOn_conjTranspose_mul s), braket_ket, ite_eq_left rfl]

/-- Undoing one rotation changes a covariance by at most `6 ‖U_I - 1‖`, lines 1135-1141. -/
theorem norm_cov_insert_sub_le (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {s : Finset (Interval n)}
    {I : Interval n} (hI : I ∉ s) (σ : Config n) :
    ‖cov (R.prodOn (insert I s) *ᵥ ket σ) A B - cov (R.prodOn s *ᵥ ket σ) A B‖ ≤
      6 * ‖R.U I - 1‖ := by
  refine (norm_cov_sub_cov_le (R.braket_prodOn_ket _ σ) (R.braket_prodOn_ket _ σ) hA1 hB1).trans ?_
  have e : R.prodOn (insert I s) *ᵥ ket σ - R.prodOn s *ᵥ ket σ =
      (R.U I - 1) *ᵥ (R.prodOn s *ᵥ ket σ) := by
    rw [R.prodOn_insert hI, sub_mulVec, one_mulVec, mulVec_mulVec]
  have := Matrix.l2_opNorm_mulVec (R.U I - 1)
    (toLp 2 (R.prodOn s *ᵥ ket σ) : EuclideanSpace ℂ (Config n))
  rw [norm_toLp_of_unit (R.braket_prodOn_ket s σ), mul_one] at this
  rw [e]
  exact mul_le_mul_of_nonneg_left (by simpa using this) (by norm_num)

open Classical in
/-- The general bound behind (3.24) and the bound of Section 3.4: for contractions with disjoint
supports the covariance in `U|σ⟩` is at most the sum, over the words of `σ` that meet both supports, of numbers `b_I`
with `b_I ≥ 2` (bad words) or `b_I ≥ 6 ‖U_I - 1‖` (the others). -/
theorem norm_cov_total_le (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b : Interval n → ℝ}
    (hb : ∀ I, 2 ≤ b I ∨ 6 * ‖R.U I - 1‖ ≤ b I) (σ : Config n) :
    ‖cov (R.total *ᵥ ket σ) A B‖ ≤
      ∑ I with R.occ I σ ∧ ¬Disjoint I.sites S ∧ ¬Disjoint I.sites T, b I := by
  set X := Finset.univ.filter fun I : Interval n =>
    R.occ I σ ∧ ¬Disjoint I.sites S ∧ ¬Disjoint I.sites T
  have b0 : ∀ I, 0 ≤ b I := fun I => (hb I).elim (fun h => by linarith) fun h =>
    le_trans (by positivity) h
  by_cases h2 : ∃ I ∈ X, 2 ≤ b I
  · obtain ⟨I, hI, h2⟩ := h2
    calc _ ≤ 2 := norm_cov_le_two (R.braket_prodOn_ket _ σ) hA1 hB1
      _ ≤ b I := h2
      _ ≤ _ := Finset.single_le_sum (fun J _ => b0 J) hI
  · have hs : ∀ I ∈ X, 6 * ‖R.U I - 1‖ ≤ b I := fun I hI =>
      (hb I).resolve_left fun h => h2 ⟨I, hI, h⟩
    have main : ∀ Y ⊆ X, ‖cov (R.prodOn (Y ∪ Xᶜ) *ᵥ ket σ) A B‖ ≤ ∑ I ∈ Y, b I := by
      intro Y
      induction Y using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.empty_union, R.cov_prodOn_eq_zero hST hA hB, norm_zero, Finset.sum_empty]
        intro I hI ho
        by_contra hc
        push Not at hc
        exact (Finset.mem_compl.1 hI) (Finset.mem_filter.2 ⟨Finset.mem_univ I, ho, hc.1, hc.2⟩)
      | insert I Y hIY ih =>
        intro hY
        have hIX : I ∈ X := hY (Finset.mem_insert_self I Y)
        have hI : I ∉ Y ∪ Xᶜ := by simp [hIY, hIX]
        rw [Finset.insert_union, Finset.sum_insert hIY]
        have h1 := R.norm_cov_insert_sub_le hA1 hB1 hI σ
        have h3 := ih ((Finset.subset_insert I Y).trans hY)
        have h4 := norm_le_norm_add_norm_sub' (cov (R.prodOn (insert I (Y ∪ Xᶜ)) *ᵥ ket σ) A B)
          (cov (R.prodOn (Y ∪ Xᶜ) *ᵥ ket σ) A B)
        have h5 := hs I hIX
        linarith
    have := main X subset_rfl
    rwa [Finset.union_compl] at this

end RotationSystem

/-- First part, lines 1132-1133: an interval meeting both sides of `K` contains `K`. -/
theorem OppositeSides.subset {K : Interval n} (h : OppositeSides K S T) {I : Interval n}
    (hS : ¬Disjoint I.sites S) (hT : ¬Disjoint I.sites T) : K.sites ⊆ I.sites := by
  rw [Finset.not_disjoint_iff] at hS hT
  obtain ⟨x, hx, hxS⟩ := hS
  obtain ⟨y, hy, hyT⟩ := hT
  rw [Interval.mem_sites] at hx hy
  rw [Interval.sites_subset]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h1 x hxS; have := h2 y hyT
    simp only [Fin.lt_def] at *; omega
  · have := h1 y hyT; have := h2 x hxS
    simp only [Fin.lt_def] at *; omega

theorem OppositeSides.disjoint {K : Interval n} (h : OppositeSides K S T) : Disjoint S T := by
  have hK : K.first ≤ K.last := K.le
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd ((h1 x hx).trans_le hK) (h2 x hx').not_gt
  · exact absurd ((h1 x hx').trans_le hK) (h2 x hx).not_gt

/-- Lines 1132-1133: a word meeting both sides contains `K`, and at most one word of `σ` does. -/
theorem RotationSystem.occ_unique (R : RotationSystem n) {K : Interval n}
    {σ : Config n} {I J : Interval n} (hI : R.occ I σ) (hJ : R.occ J σ) (hKI : K.sites ⊆ I.sites)
    (hKJ : K.sites ⊆ J.sites) : I = J := by
  by_contra h
  exact Finset.disjoint_left.1 (R.occ_disjoint σ I J hI hJ h) (hKI K.first_mem_sites)
    (hKJ K.first_mem_sites)

namespace RotationSystem

variable (R : RotationSystem n) {K : Interval n} {σ : Config n} {I : Interval n}

theorem conjTranspose_mul_total (I : Interval n) :
    (R.U I)ᴴ * R.total = R.prodOn (Finset.univ.erase I) := by
  rw [total, ← Finset.insert_erase (Finset.mem_univ I), R.prodOn_insert (Finset.notMem_erase I _),
    ← Matrix.mul_assoc, R.conjTranspose_mul_self, Matrix.one_mul,
    Finset.insert_erase (Finset.mem_univ I)]

/-- Lines 1133-1135: if `ψ = U|σ⟩` and `σ` has a word on `I ⊇ K`, then `Cov(A,B) = 0` in `U_I† ψ`. -/
theorem cov_undo_eq_zero (hK : OppositeSides K S T) (hA : SupportedIn S A) (hB : SupportedIn T B)
    (hI : R.occ I σ) (hKI : K.sites ⊆ I.sites) :
    cov ((R.U I)ᴴ *ᵥ (R.total *ᵥ ket σ)) A B = 0 := by
  rw [mulVec_mulVec, R.conjTranspose_mul_total]
  refine R.cov_prodOn_eq_zero hK.disjoint hA hB _ σ fun J hJ ho => ?_
  by_contra hc
  push Not at hc
  exact (Finset.ne_of_mem_erase hJ) (R.occ_unique ho hI (hK.subset hc.1 hc.2) hKI)

/-- Lines 1135-1141: `|Cov_ψ(A,B)| ≤ 6 ‖U_I - 1‖` for `ψ = U|σ⟩`, if `σ` has a word on `I ⊇ K`. -/
theorem norm_cov_le_of_occ (hK : OppositeSides K S T) (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (hI : R.occ I σ)
    (hKI : K.sites ⊆ I.sites) : ‖cov (R.total *ᵥ ket σ) A B‖ ≤ 6 * ‖R.U I - 1‖ := by
  have h0 := R.cov_undo_eq_zero hK hA hB hI hKI
  rw [mulVec_mulVec, R.conjTranspose_mul_total] at h0
  have := R.norm_cov_insert_sub_le hA1 hB1 (Finset.notMem_erase I Finset.univ) σ
  rwa [Finset.insert_erase (Finset.mem_univ I), h0, sub_zero] at this

end RotationSystem

end SpinCorrelations
