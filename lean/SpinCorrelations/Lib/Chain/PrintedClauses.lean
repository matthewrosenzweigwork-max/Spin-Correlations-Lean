module

public import SpinCorrelations.Lib.Chain.CutBlocks
public import SpinCorrelations.Lib.Chain.FreeCount
public import SpinCorrelations.Lib.Chain.UnboundedRange
public import SpinCorrelations.Lib.Chain.WordZZCov
public import SpinCorrelations.Lib.Rot.ExampleWord
public import SpinCorrelations.Lib.Matrix.Resonance

/-! # Printed clauses of steps whose conclusion is proved elsewhere -/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### One pair of a word (lines 662-677) -/

/-- Lines 662-672, for each `j`: the four consecutive spins starting at `a_j - 1` are `(-, s_j, -s_j, +)`, and the fields on the
middle two sites and the three bonds incident to these sites contribute
`f_{a_j} s_j - f_{a_j+1} s_j - b_{a_j-1} s_j - b_{a_j} s_j² - b_{a_j+1} s_j = v_j s_j - b_{a_j}`. Here `a_j` has the value `a + 5 + 4j`, `j` from zero. -/
theorem word_pair_terms (γ : ℝ) (ω : Disorder n) {m a : ℕ} {h : a + wordLen m ≤ n} {σ : Config n} {s : SignVec m}
    (hs : window a h σ = word s) (j : Fin m) :
    (spinN σ (a + 4 + 4 * j) = -1 ∧ spinN σ (a + 5 + 4 * j) = spin (s j) ∧ spinN σ (a + 6 + 4 * j) = -spin (s j) ∧ spinN σ (a + 7 + 4 * j) = 1) ∧
      siteFieldN γ ω (a + 5 + 4 * j) * spinN σ (a + 5 + 4 * j) + siteFieldN γ ω (a + 6 + 4 * j) * spinN σ (a + 6 + 4 * j) +
          bondN γ ω (a + 4 + 4 * j) * (spinN σ (a + 4 + 4 * j) * spinN σ (a + 5 + 4 * j)) +
          bondN γ ω (a + 5 + 4 * j) * (spinN σ (a + 5 + 4 * j) * spinN σ (a + 6 + 4 * j)) +
          bondN γ ω (a + 6 + 4 * j) * (spinN σ (a + 6 + 4 * j) * spinN σ (a + 7 + 4 * j)) =
        siteFieldN γ ω (a + 5 + 4 * j) * spin (s j) - siteFieldN γ ω (a + 6 + 4 * j) * spin (s j) - bondN γ ω (a + 4 + 4 * j) * spin (s j) -
          bondN γ ω (a + 5 + 4 * j) * (spin (s j) : ℝ) ^ 2 - bondN γ ω (a + 6 + 4 * j) * spin (s j) ∧
      siteFieldN γ ω (a + 5 + 4 * j) * spin (s j) - siteFieldN γ ω (a + 6 + 4 * j) * spin (s j) - bondN γ ω (a + 4 + 4 * j) * spin (s j) -
          bondN γ ω (a + 5 + 4 * j) * (spin (s j) : ℝ) ^ 2 - bondN γ ω (a + 6 + 4 * j) * spin (s j) =
        effField γ ω m a h j * spin (s j) - bondCoupling γ ω (a + 5 + 4 * j) (by have := j.2; unfold wordLen at h; omega) := by
  have hj := j.2
  have hk : wordLen m = 4 * m + 10 := rfl
  obtain ⟨g4, g5, g6, g7, -⟩ := spinN_word_group hs j
  have f5 : siteFieldN γ ω (a + 5 + 4 * j) = siteField γ ω (a + 5 + 4 * j) (by omega) := by rw [siteFieldN, dite_eq_left]
  have f6 : siteFieldN γ ω (a + 6 + 4 * j) = siteField γ ω (a + 6 + 4 * j) (by omega) := by rw [siteFieldN, dite_eq_left]
  have b4 : bondN γ ω (a + 4 + 4 * j) = bondCoupling γ ω (a + 4 + 4 * j) (by omega) := by rw [bondN, dite_eq_left]
  have b5 : bondN γ ω (a + 5 + 4 * j) = bondCoupling γ ω (a + 5 + 4 * j) (by omega) := by rw [bondN, dite_eq_left]
  have b6 : bondN γ ω (a + 6 + 4 * j) = bondCoupling γ ω (a + 6 + 4 * j) (by omega) := by rw [bondN, dite_eq_left]
  have q : (spin (s j) : ℝ) ^ 2 = 1 := by cases s j <;> simp [spin]
  refine ⟨⟨g4, g5, g6, g7⟩, ?_, ?_⟩
  · rw [g4, g5, g6, g7]; ring
  · rw [q, f5, f6, b4, b5, b6]
    simp only [effField]
    ring

/-! ### The covariances of a central vector and of a resonant vector -/

/-- Lines 1237-1246, every member, for the letters `Z_{x_i}`, `Z_{y_i}` of a word and a unit eigenvector `φ` of `K(v,t)` for a central level:
`Cov ≤ -‖P₀φ‖² + ‖(1-P₀)φ‖² + (4q)² = -1 + 2‖(1-P₀)φ‖² + (4q)² ≤ -1 + 24q²`. The premise on the fields is lines 695-701. -/
theorem cov_letters_members {m : ℕ} (hm : 3 ≤ m) {v : Fin m → ℝ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq8 : q < 1 / 8)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) {φ : SignVec m → ℂ} (hφ : braket φ φ = 1) {E : ℝ}
    (hE : E = sMin (matM v t) ∨ E = -sMin (matM v t)) (h : opK v t *ᵥ φ = (E : ℂ) • φ) :
    cov φ (letterZ m 5) (letterZ m (4 * m + 2)) = ((cov φ (letterZ m 5) (letterZ m (4 * m + 2))).re : ℂ) ∧
      (cov φ (letterZ m 5) (letterZ m (4 * m + 2))).re ≤
        -vnorm (projP0 m *ᵥ φ) ^ 2 + vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 ∧
      -vnorm (projP0 m *ᵥ φ) ^ 2 + vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 =
        -1 + 2 * vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 ∧
      -1 + 2 * vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 ≤ -1 + 24 * q ^ 2 := by
  obtain ⟨-, a1, a2, a3⟩ := projP0_letters hm
  have hP := isStarProjection_projP0 (m := m) (by omega)
  have h3 := (central_eigenvector_close (by omega) ht hq hq8 hd hφ hE h).1
  have hXY : (letterZ m 5 * letterZ m (4 * m + 2)).IsHermitian := by
    unfold letterZ
    rw [diagonal_mul_diagonal]
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun _ => by simp [Pi.star_apply])
  obtain ⟨-, b1, b2, -, -⟩ := cov_le_of_close hP hφ (norm_letterZ_le m 5) (norm_letterZ_le m (4 * m + 2)) (letterZ_isHermitian m 5)
    (letterZ_isHermitian m _) hXY a1 a2 a3 h3
  obtain ⟨-, -, c⟩ := unit_split hP hφ
  have e : -vnorm (projP0 m *ᵥ φ) ^ 2 + vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 =
      -1 + 2 * vnorm ((1 - projP0 m) *ᵥ φ) ^ 2 + (4 * q) ^ 2 := by linarith
  have h5 := pow_le_pow_left₀ (vnorm_nonneg _) h3 2
  exact ⟨b1, e ▸ b2, e, by nlinarith⟩

/-- Lines 1436-1443, every member, for `A = J ⊗ 1`, `B = 1 ⊗ J` (`J` the current on the pair `(s_2,-s_2)`) and a unit vector `φ` with `‖φ - Ω‖ < 1/32`:
each of the three expectations changes by at most `2‖φ - Ω‖ < 1/16`, and `|Cov_φ(A,B)| ≥ |⟨φ,ABφ⟩| - |⟨φ,Aφ⟩||⟨φ,Bφ⟩| ≥ 1 - 1/16 - 1/16² ≥ 1/2`. -/
theorem current_cov_members {m : ℕ} (hm : 2 ≤ m) {φ : SignVec m × SignVec m → ℂ} (hφ : braket φ φ = 1) (hd : vnorm (φ - omegaSign m) < 1 / 32) :
    let A := signJ m ⊗ₖ (1 : Matrix (SignVec m) (SignVec m) ℂ)
    let B := (1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ signJ m
    (∀ C ∈ ({A * B, A, B} : Set (Matrix (SignVec m × SignVec m) (SignVec m × SignVec m) ℂ)),
        ‖braket φ (C *ᵥ φ) - braket (omegaSign m) (C *ᵥ omegaSign m)‖ ≤ 2 * vnorm (φ - omegaSign m)) ∧
      2 * vnorm (φ - omegaSign m) < 1 / 16 ∧
      ‖braket φ ((A * B) *ᵥ φ)‖ - ‖braket φ (A *ᵥ φ)‖ * ‖braket φ (B *ᵥ φ)‖ ≤ ‖cov φ A B‖ ∧
      1 - 1 / 16 - 1 / 16 ^ 2 ≤ ‖braket φ ((A * B) *ᵥ φ)‖ - ‖braket φ (A *ᵥ φ)‖ * ‖braket φ (B *ᵥ φ)‖ ∧
      (1 : ℝ) / 2 ≤ 1 - 1 / 16 - 1 / 16 ^ 2 := by
  intro A B
  obtain ⟨j1, j2⟩ := signJ_mulVec hm
  obtain ⟨b1, b2, b3⟩ := current_omegaSign (m := m) (by omega) j1 j2
  have hΩ := braket_omegaSign (m := m) (by omega)
  have hA : ‖A‖ ≤ 1 := (norm_kronecker_one_le _).trans (norm_signJ_le m)
  have hB : ‖B‖ ≤ 1 := (norm_one_kronecker_le _).trans (norm_signJ_le m)
  have hAB : ‖A * B‖ ≤ 1 := (norm_mul_le A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])
  have h1 := norm_expectation_sub_le_two_mul hφ hΩ hAB
  have h2 := norm_expectation_sub_le_two_mul hφ hΩ hA
  have h3 := norm_expectation_sub_le_two_mul hφ hΩ hB
  refine ⟨?_, by linarith, ?_, ?_, by norm_num⟩
  · rintro C (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
  · unfold cov
    rw [← norm_mul]
    exact norm_sub_norm_le _ _
  · have h0 : braket (omegaSign m) ((A * B) *ᵥ omegaSign m) = -1 := by
      rw [show (A * B) *ᵥ omegaSign m = -omegaSign m from b1, ← hΩ]; simp [braket]
    rw [h0, sub_neg_eq_add] at h1
    rw [show braket (omegaSign m) (A *ᵥ omegaSign m) = 0 from b2, sub_zero] at h2
    rw [show braket (omegaSign m) (B *ᵥ omegaSign m) = 0 from b3, sub_zero] at h3
    have h4 := norm_sub_le (braket φ ((A * B) *ᵥ φ) + 1) (braket φ ((A * B) *ᵥ φ))
    rw [add_sub_cancel_left, norm_one] at h4
    have h5 : ‖braket φ (A *ᵥ φ)‖ * ‖braket φ (B *ᵥ φ)‖ ≤ 1 / 16 * (1 / 16) :=
      mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by norm_num)
    linarith

/-- Line 1491, the values of the vectors: `(z ⊗ 1)Ω = (1 ⊗ z)Ω = (p_1 ⊗ p_1 - q_D ⊗ q_D)/√2` and `(z ⊗ z)Ω = Ω`, for `z = Z_{a_1} Z_{a_2}` on the
words. Orthogonality to `Ω` and the value one of the covariance are `wordZZ_cov`. -/
theorem wordZZ_omega {m : ℕ} (hm : 2 ≤ m) :
    (wordZZ m hm ⊗ₖ (1 : Op (wordLen m))) *ᵥ omegaVec m = ((√2 : ℝ) : ℂ)⁻¹ •
        (prodVec (wordIso m *ᵥ pVec m 1) (wordIso m *ᵥ pVec m 1) - prodVec (wordIso m *ᵥ qVec m (2 ^ (m - 1))) (wordIso m *ᵥ qVec m (2 ^ (m - 1)))) ∧
      ((1 : Op (wordLen m)) ⊗ₖ wordZZ m hm) *ᵥ omegaVec m = ((√2 : ℝ) : ℂ)⁻¹ •
        (prodVec (wordIso m *ᵥ pVec m 1) (wordIso m *ᵥ pVec m 1) - prodVec (wordIso m *ᵥ qVec m (2 ^ (m - 1))) (wordIso m *ᵥ qVec m (2 ^ (m - 1)))) ∧
      (wordZZ m hm ⊗ₖ wordZZ m hm) *ᵥ omegaVec m = omegaVec m := by
  obtain ⟨h1, h2⟩ := wordZZ_mulVec hm
  have hneg : ∀ φ ψ : Config (wordLen m) → ℂ, prodVec (-φ) ψ = -prodVec φ ψ ∧ prodVec φ (-ψ) = -prodVec φ ψ :=
    fun φ ψ => ⟨funext fun x => neg_mul _ _, funext fun x => mul_neg _ _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [omegaVec_eq, mulVec_smul, mulVec_add, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, one_mulVec, one_mulVec,
      h1, h2, (hneg _ _).1, ← sub_eq_add_neg]
  · rw [omegaVec_eq, mulVec_smul, mulVec_add, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, one_mulVec, one_mulVec,
      h1, h2, (hneg _ _).2, ← sub_eq_add_neg]
  · rw [omegaVec_eq, mulVec_smul, mulVec_add, kronecker_mulVec_prodVec, kronecker_mulVec_prodVec, h1, h2, (hneg _ _).1, (hneg _ _).2, neg_neg]

/-! ### The dimension of the free space (lines 1291-1311) -/

namespace WordFamily

variable (F : WordFamily)

open Classical in
/-- `P_I` on the spins outside the two selected words, for the word interval with `c` sites to its left (lines 1291-1296). -/
noncomputable def restProj (n j a b c : ℕ) : Matrix (RestConfig (twoBlocks n (F.size j) a b)) (RestConfig (twoBlocks n (F.size j) a b)) ℂ :=
  diagonal fun ρ => if ∃ hc : c + wordLen (F.size j) ≤ n, HasWord (F.size j) c hc (glue _ (fun _ => false) ρ) then 1 else 0

/-- `𝓕 = ⋂_{I ∈ T} ker P_I` (lines 1292-1295), as a subspace. -/
noncomputable def freeSpace (n j a b : ℕ) : Submodule ℂ (RestConfig (twoBlocks n (F.size j) a b) → ℂ) :=
  ⨅ c ∈ F.excluded n j a b, LinearMap.ker (F.restProj n j a b c).mulVecLin

variable {F} {j a r : ℕ}

/-- The dimension of `𝓕` is the number of free configurations; it is at least `2^N` minus the sum of the ranks. -/
theorem finrank_freeSpace (n j a b : ℕ) : Module.finrank ℂ (F.freeSpace n j a b) = Fintype.card (F.FreeRest n j a b) ∧
    Fintype.card (RestConfig (twoBlocks n (F.size j) a b)) ≤ Module.finrank ℂ (F.freeSpace n j a b) + ∑ c ∈ F.excluded n j a b, (F.restProj n j a b c).rank := by
  classical
  let bad : RestConfig (twoBlocks n (F.size j) a b) → Prop := fun ρ =>
    ∃ c ∈ F.excluded n j a b, ∃ hc : c + wordLen (F.size j) ≤ n, HasWord (F.size j) c hc (glue _ (fun _ => false) ρ)
  have hker : F.freeSpace n j a b = LinearMap.ker (diagonal fun ρ => if bad ρ then (1 : ℂ) else 0).mulVecLin := by
    ext ψ
    simp only [freeSpace, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, restProj, funext_iff, mulVec_diagonal, Pi.zero_apply, ite_mul, one_mul, zero_mul,
      ite_eq_right_iff]
    exact ⟨fun h ρ ⟨c, hc, hw⟩ => h c hc ρ hw, fun h c hc ρ hw => h ρ ⟨c, hc, hw⟩⟩
  have hrank : ∀ (p : RestConfig (twoBlocks n (F.size j) a b) → Prop) [DecidablePred p], (diagonal fun ρ => if p ρ then (1 : ℂ) else 0).rank = (Finset.univ.filter p).card := by
    intro p _
    rw [rank_diagonal, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun ρ => by simp)
  have hdim := LinearMap.finrank_range_add_finrank_ker (diagonal fun ρ => if bad ρ then (1 : ℂ) else 0).mulVecLin
  rw [← hker, Module.finrank_fintype_fun_eq_card] at hdim
  have h1 : (Finset.univ.filter bad).card + Module.finrank ℂ (F.freeSpace n j a b) = Fintype.card (RestConfig (twoBlocks n (F.size j) a b)) := by
    rw [← hrank, ← finrank_range_mulVecLin]; exact hdim
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (RestConfig (twoBlocks n (F.size j) a b)))) bad
  rw [Finset.card_univ] at h2
  have h3 : Fintype.card (F.FreeRest n j a b) = (Finset.univ.filter fun ρ => ¬bad ρ).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun ρ => ?_)
    constructor
    · rintro h ⟨c, hc, hw, hw'⟩
      obtain ⟨-, -, hd, hr⟩ := Finset.mem_filter.1 hc
      exact h c hw hd hr hw'
    · intro h c hc hd hr hw
      exact h ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc, hd, hr⟩, hc, hw⟩
  refine ⟨by omega, ?_⟩
  have h4 : (Finset.univ.filter bad).card ≤ ∑ c ∈ F.excluded n j a b, (F.restProj n j a b c).rank := by
    have e : Finset.univ.filter bad = (F.excluded n j a b).biUnion fun c => Finset.univ.filter fun ρ =>
        ∃ hc : c + wordLen (F.size j) ≤ n, HasWord (F.size j) c hc (glue _ (fun _ => false) ρ) := by
      ext ρ
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [e]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)
    exact le_of_eq (hrank _).symm
  omega

/-- Lines 1291-1300, every member of (4.2), for every word family with `ex j ≤ size j` (`= m` for `W`): with `N = n - 2k`
each `P_I`, `I ∈ T`, has rank `2^m 2^(N-k)` on the remaining spins, `dim 𝓕` is the number of free configurations, and
`2^{-N} dim 𝓕 ≥ 1 - 2^{-N} ∑_{I ∈ T} rank P_I ≥ 1 - 4 · 2^m 2^(m-k) ≥ 1/2`. -/
theorem free_exterior (hj : F.j₀ ≤ j) (hex : F.ex j ≤ F.size j) (hr : r ∈ F.dist j) (hF : a + (wordLen (F.size j) + r) ≤ n) :
    let N := n - 2 * wordLen (F.size j)
    (∀ c ∈ F.excluded n j a (a + r), (F.restProj n j a (a + r) c).rank = 2 ^ F.size j * 2 ^ (N - wordLen (F.size j))) ∧
      Module.finrank ℂ (F.freeSpace n j a (a + r)) = Fintype.card (F.FreeRest n j a (a + r)) ∧
      1 - ((2 : ℝ) ^ N)⁻¹ * ∑ c ∈ F.excluded n j a (a + r), ((F.restProj n j a (a + r) c).rank : ℝ) ≤
        ((2 : ℝ) ^ N)⁻¹ * Module.finrank ℂ (F.freeSpace n j a (a + r)) ∧
      1 - 4 * 2 ^ F.ex j * (2 : ℝ) ^ ((F.size j : ℤ) - wordLen (F.size j)) ≤
        1 - ((2 : ℝ) ^ N)⁻¹ * ∑ c ∈ F.excluded n j a (a + r), ((F.restProj n j a (a + r) c).rank : ℝ) ∧
      1 / 2 ≤ 1 - 4 * 2 ^ F.ex j * (2 : ℝ) ^ ((F.size j : ℤ) - wordLen (F.size j)) := by
  classical
  intro N
  set k := wordLen (F.size j) with hk
  have hr3 : 3 * k ≤ r := F.dist_ge hj hr
  have hN := card_off_twoBlocks (n := n) (m := F.size j) (a := a) (b := a + r) (by omega) (by omega) (F.disjoint_selected hj hr)
  have h1 : ∀ c ∈ F.excluded n j a (a + r), (F.restProj n j a (a + r) c).rank = 2 ^ F.size j * 2 ^ (N - k) := by
    intro c hc
    obtain ⟨-, hc, hd, -⟩ := Finset.mem_filter.1 hc
    have h := rank_word_projection (blockInRest hc hd)
    rw [hN] at h
    rw [← h, restProj]
    congr 2
    funext ρ
    refine if_congr ?_ rfl rfl
    rw [← hasWord_rest_iff hc hd]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc, h⟩⟩
  obtain ⟨h2, h3⟩ := F.finrank_freeSpace n j a (a + r)
  have hcard : Fintype.card (RestConfig (twoBlocks n (F.size j) a (a + r))) = 2 ^ N := by rw [Fintype.card_fun, hN, Fintype.card_bool]
  rw [hcard] at h3
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have hkN : k ≤ N := by omega
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · have h3' : (2 : ℝ) ^ N ≤ Module.finrank ℂ (F.freeSpace n j a (a + r)) + ∑ c ∈ F.excluded n j a (a + r), ((F.restProj n j a (a + r) c).rank : ℝ) := by
      exact_mod_cast h3
    have := mul_le_mul_of_nonneg_left h3' (inv_pos.2 hp).le
    rw [inv_mul_cancel₀ hp.ne', mul_add] at this
    linarith
  · refine sub_le_sub_left ?_ 1
    have e : ∑ c ∈ F.excluded n j a (a + r), ((F.restProj n j a (a + r) c).rank : ℝ) = (F.excluded n j a (a + r)).card * (2 ^ F.size j * 2 ^ (N - k)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun c hc => by rw [h1 c hc]; push_cast; rfl
    have hc : ((F.excluded n j a (a + r)).card : ℝ) ≤ 4 * 2 ^ F.ex j := by exact_mod_cast F.card_excluded_le n j a (a + r)
    have e2 : (2 : ℝ) ^ N = 2 ^ (N - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkN]
    rw [e, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, inv_mul_eq_div, div_le_iff₀ hp]
    calc ((F.excluded n j a (a + r)).card : ℝ) * (2 ^ F.size j * 2 ^ (N - k)) ≤ 4 * 2 ^ F.ex j * (2 ^ F.size j * 2 ^ (N - k)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [e2]; field_simp
  · have h5 : (4 : ℝ) * 2 ^ F.ex j * (2 : ℝ) ^ ((F.size j : ℤ) - k) ≤ 1 / 2 := by
      have hp : 4 * 2 ^ F.ex j * 2 ^ F.size j * 2 ≤ 2 ^ k := by
        calc _ = 2 ^ (2 + F.ex j + F.size j + 1) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl]; ring
          _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [hk]; unfold wordLen; omega)
      have hp' : (4 : ℝ) * 2 ^ F.ex j * 2 ^ F.size j * 2 ≤ 2 ^ k := by exact_mod_cast hp
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    linarith

end WordFamily

/-- The quotient of two central binomial coefficients as a product. -/
theorem centralBinom_ratio (i l : ℕ) : (Nat.centralBinom i : ℝ) / Nat.centralBinom (i + l) =
    ((4 : ℝ) ^ l)⁻¹ * ∏ p ∈ Finset.range l, (2 * ((i : ℝ) + l) - 2 * p) / (2 * ((i : ℝ) + l) - 2 * p - 1) := by
  induction l with
  | zero => simp [(Nat.cast_ne_zero (R := ℝ)).2 (Nat.centralBinom_ne_zero i)]
  | succ l ih =>
    have h : ((i : ℝ) + l + 1) * Nat.centralBinom (i + l + 1) = 2 * (2 * ((i : ℝ) + l) + 1) * Nat.centralBinom (i + l) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (i + l)
    have h0 : (Nat.centralBinom (i + l) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.centralBinom_ne_zero _)
    have h1 : (Nat.centralBinom (i + l + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.centralBinom_ne_zero _)
    have h2 : (2 * ((i : ℝ) + l) + 1) ≠ 0 := by positivity
    have h3 : (Nat.centralBinom i : ℝ) / Nat.centralBinom (i + l + 1) =
        (Nat.centralBinom i : ℝ) / Nat.centralBinom (i + l) * (4⁻¹ * ((2 * ((i : ℝ) + l) + 2) / (2 * ((i : ℝ) + l) + 1))) := by
      field_simp
      linear_combination (-2 * (Nat.centralBinom i : ℝ)) * h
    rw [Finset.prod_range_succ', ← add_assoc, h3, ih, pow_succ]
    have e : ∀ p : ℕ, (2 * ((i : ℝ) + ((l + 1 : ℕ) : ℝ)) - 2 * ((p + 1 : ℕ) : ℝ)) = 2 * ((i : ℝ) + l) - 2 * p := fun p => by push_cast; ring
    simp only [e]
    have e' : (2 * ((i : ℝ) + ((l + 1 : ℕ) : ℝ)) - 2 * ((0 : ℕ) : ℝ)) = 2 * ((i : ℝ) + l) + 2 := by push_cast; ring
    rw [e', show 2 * ((i : ℝ) + l) + 2 - 1 = 2 * ((i : ℝ) + l) + 1 by ring, mul_inv]
    ring

/-- The second telescoping product. -/
theorem prod_even_ratio {i : ℕ} (hi : 0 < i) (l : ℕ) :
    ∏ p ∈ Finset.range l, (2 * ((i : ℝ) + l) - 2 * p) / (2 * ((i : ℝ) + l) - 2 * p - 2) = 2 * ((i : ℝ) + l) / (2 * i) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  induction l with
  | zero => simp [hi'.ne']
  | succ l ih =>
    have e : ∀ p : ℕ, (2 * ((i : ℝ) + ((l + 1 : ℕ) : ℝ)) - 2 * ((p + 1 : ℕ) : ℝ)) = 2 * ((i : ℝ) + l) - 2 * p := fun p => by push_cast; ring
    rw [Finset.prod_range_succ']
    simp only [e]
    rw [ih]
    push_cast
    have : (0 : ℝ) < (i : ℝ) + l := by positivity
    rw [show 2 * ((i : ℝ) + (l + 1)) - 2 * 0 - 2 = 2 * ((i : ℝ) + l) by ring]
    field_simp
    ring

/-- Lines 1303-1311, every member, for `N` even and `N ≥ 2k`, `k = k_m`: the fraction of the neutral configurations of `N` spins that `P_I` excludes is
`2^m binom(N-k,(N-k)/2)/binom(N,N/2) = 2^{m-k} ∏_{i<k/2} (N-2i)/(N-2i-1) ≤ 2^{m-k} ∏_{i<k/2} (N-2i)/(N-2i-2) = 2^{m-k} N/(N-k) ≤ 2^{m-k+1}`.
(The numerator is `card_neutral_word_config`.) -/
theorem neutral_word_products (m : ℕ) {N : ℕ} (hN : Even N) (hN2 : 2 * wordLen m ≤ N) :
    (2 : ℝ) ^ m * ((N - wordLen m).choose ((N - wordLen m) / 2) : ℝ) / (N.choose (N / 2) : ℝ) =
        2 ^ ((m : ℤ) - wordLen m) * ∏ i ∈ Finset.range (wordLen m / 2), ((N : ℝ) - 2 * i) / ((N : ℝ) - 2 * i - 1) ∧
      (2 : ℝ) ^ ((m : ℤ) - wordLen m) * ∏ i ∈ Finset.range (wordLen m / 2), ((N : ℝ) - 2 * i) / ((N : ℝ) - 2 * i - 1) ≤
        2 ^ ((m : ℤ) - wordLen m) * ∏ i ∈ Finset.range (wordLen m / 2), ((N : ℝ) - 2 * i) / ((N : ℝ) - 2 * i - 2) ∧
      (2 : ℝ) ^ ((m : ℤ) - wordLen m) * ∏ i ∈ Finset.range (wordLen m / 2), ((N : ℝ) - 2 * i) / ((N : ℝ) - 2 * i - 2) =
        2 ^ ((m : ℤ) - wordLen m) * ((N : ℝ) / ((N : ℝ) - wordLen m)) ∧
      (2 : ℝ) ^ ((m : ℤ) - wordLen m) * ((N : ℝ) / ((N : ℝ) - wordLen m)) ≤ 2 ^ ((m : ℤ) - wordLen m + 1) := by
  obtain ⟨M, rfl⟩ := hN
  have hk : wordLen m = 2 * (2 * m + 5) := by unfold wordLen; ring
  set l := 2 * m + 5 with hl
  rw [hk] at hN2 ⊢
  obtain ⟨i, rfl⟩ : ∃ i, M = i + l := ⟨M - l, by omega⟩
  have hi : l ≤ i := by omega
  have hi0 : 0 < i := by omega
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi0
  have e1 : i + l + (i + l) - 2 * l = 2 * i := by omega
  have e2 : i + l + (i + l) = 2 * (i + l) := by ring
  have e4 : ((i + l + (i + l) : ℕ) : ℝ) = 2 * ((i : ℝ) + l) := by push_cast; ring
  rw [e1, e4, e2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
    ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  have hp : (2 : ℝ) ^ ((m : ℤ) - ((2 * l : ℕ) : ℤ)) = 2 ^ m * (4 ^ l)⁻¹ := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_mul]; norm_num [div_eq_mul_inv]
  have hP := prod_even_ratio hi0 l
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, centralBinom_ratio, hp, mul_assoc]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_) (by positivity)
    all_goals
      have h1 : (p : ℝ) + 1 ≤ l := by exact_mod_cast Finset.mem_range.1 hp
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · rw [hP]
    congr 2
    push_cast; ring
  · rw [zpow_add₀ two_ne_zero, zpow_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (l : ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (2 * ((i : ℝ) + l) - ((2 * l : ℕ) : ℝ)) = 2 * i := by push_cast; ring
    rw [h2, div_le_iff₀ (by positivity)]
    linarith

/-! ### The terms of `H_n` at one site (lines 1692-1712) -/

theorem commute_pauliZ_of {x : Fin n} {A : Op n} (h : ∀ σ τ, A σ τ ≠ 0 → σ x = τ x) : Commute (pauliZ x) A := by
  refine commute_diagonal_of_mem fun σ τ hne => ?_
  by_contra h0
  exact hne (by rw [h σ τ h0])

theorem mul_one_sub_wordProjSum_eq_zero {x : Fin n} {A : Op n} (h : ∀ σ τ, A σ τ ≠ 0 → InWord τ x) : A * (1 - wordProjSum x) = 0 := by
  classical
  rw [(wordProjSum_eq x).1, ← diagonal_one, diagonal_sub]
  ext σ τ
  rw [mul_diagonal, Matrix.zero_apply]
  by_cases h0 : A σ τ = 0
  · rw [h0, zero_mul]
  · rw [ite_eq_left (h σ τ h0), sub_self, mul_zero]

/-- Lines 1695-1696, by the position of `x`, for every word family: on the range of `1 - P_x` the operators `V_I` with `x ∈ I` and the bridges with
`x` in one of the two ends vanish; the other `V_I` and bridges commute with `Z_x`, and so do the fields and the terms of lengths one and two. -/
theorem terms_by_position (F : WordFamily) (x : Fin n) :
    (∀ (j a : ℕ) (h : a + wordLen (F.size j) ≤ n), F.j₀ ≤ j →
      (x ∈ block n a (wordLen (F.size j)) → wordAt n (F.size j) a h (opV (F.size j)) * (1 - wordProjSum x) = 0) ∧
        (x ∉ block n a (wordLen (F.size j)) → Commute (pauliZ x) (wordAt n (F.size j) a h (opV (F.size j))))) ∧
      (∀ (j a b : ℕ) (ha : a + wordLen (F.size j) ≤ n) (hb : b + wordLen (F.size j) ≤ n), F.j₀ ≤ j →
        (x ∈ twoBlocks n (F.size j) a b → bridgeAt n (F.size j) a b ha hb * (1 - wordProjSum x) = 0) ∧
          (x ∉ twoBlocks n (F.size j) a b → Commute (pauliZ x) (bridgeAt n (F.size j) a b ha hb))) ∧
        (∀ y, Commute (pauliZ x) (pauliZ y)) ∧ ∀ I : Interval n, Commute (pauliZ x) (I.place (clW I.len)) := by
  refine ⟨fun j a h hj => ⟨fun hx => mul_one_sub_wordProjSum_eq_zero fun σ τ h0 => ?_, fun hx => commute_pauliZ_of fun σ τ h0 => ?_⟩,
    fun j a b ha hb hj => ⟨fun hx => mul_one_sub_wordProjSum_eq_zero fun σ τ h0 => ?_, fun hx => commute_pauliZ_of fun σ τ h0 => ?_⟩,
    fun y => commute_diagonal _ _, fun I => ?_⟩
  · exact ⟨_, a, h, F.size_ge j hj, (wordAt_ne_zero h0).2.1, hx⟩
  · exact (wordAt_ne_zero h0).2.2 x hx
  · obtain ⟨-, -, h1, h2, -⟩ := bridgeAt_ne_zero h0
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ⟨_, a, ha, F.size_ge j hj, h1, hx⟩
    · exact ⟨_, b, hb, F.size_ge j hj, h2, hx⟩
  · exact (bridgeAt_ne_zero h0).2.2.2.2 x hx
  · obtain ⟨d, hd⟩ := clW_isDiagonal I.len
    rw [hd, Interval.place, placeAt_diagonal]
    exact commute_diagonal _ _

/-- Lines 1695-1696, for every word family: on the range of `1 - P_x`, every term of `H_n` that could change the spin at `x` vanishes. The terms on an
interval `I` are the part of length one or two, `V_I` and the bridge on `I`, with real factors (`WordFamily.hamiltonian_eq`); the fields are diagonal. -/
theorem term_vanishes_of_changes (F : WordFamily) (x : Fin n) (I : Interval n) {T : Op n}
    (hT : T = I.place (clW I.len) ∨ T = I.place (F.wordSum I.len) ∨ T = I.place (F.bridgeSum I.len))
    (hc : ∃ σ τ, T σ τ ≠ 0 ∧ σ x ≠ τ x) (φ : Config n → ℂ) : T *ᵥ ((1 - wordProjSum x) *ᵥ φ) = 0 := by
  obtain ⟨σ, τ, h0, hne⟩ := hc
  have hnot : ¬Commute (pauliZ x) T := by
    intro h
    have h1 := congrFun (congrFun h.eq σ) τ
    rw [pauliZ, diagonal_mul, mul_diagonal, mul_comm] at h1
    have h2 := mul_left_cancel₀ h0 h1
    have h3 : ∀ p q : Bool, spin p = spin q → p = q := by decide
    exact hne (h3 _ _ (by exact_mod_cast h2))
  obtain ⟨h1, h2, -, h3⟩ := terms_by_position F x
  suffices h : T * (1 - wordProjSum x) = 0 by rw [mulVec_mulVec, h, zero_mulVec]
  rcases hT with rfl | rfl | rfl
  · exact absurd (h3 I) hnot
  · rcases F.place_wordSum I with h | ⟨j, hj, h, he⟩
    · rw [h, Matrix.zero_mul]
    · rw [he] at hnot ⊢
      by_cases hx : x ∈ block n I.first (wordLen (F.size j))
      · exact (h1 j _ _ hj).1 hx
      · exact absurd ((h1 j _ _ hj).2 hx) hnot
  · rcases F.place_bridgeSum I with h | ⟨j, r, hj, hr, h, he⟩
    · rw [h, Matrix.zero_mul]
    · rw [he] at hnot ⊢
      by_cases hx : x ∈ twoBlocks n (F.size j) I.first (I.first + r)
      · exact (h2 j _ _ _ _ hj).1 hx
      · exact absurd ((h2 j _ _ _ _ hj).2 hx) hnot

/-- Lines 1705-1712, every member: `2^{-n} tr P_x = ∑_{m ≥ 8} ∑_{I ∋ x, |I| = k_m} 2^{-n} 2^m 2^{n-k_m} ≤ ∑_{m ≥ 8} k_m 2^{m-k_m}`. -/
theorem trace_wordProjSum_eq (x : Fin n) :
    ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re =
        ∑' m : {m : ℕ // 8 ≤ m}, ∑ _I : Interval n with _I.len = wordLen m ∧ x ∈ _I.sites, ((2 : ℝ) ^ n)⁻¹ * (2 ^ (m : ℕ) * 2 ^ (n - wordLen m)) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, ∑ _I : Interval n with _I.len = wordLen m ∧ x ∈ _I.sites, ((2 : ℝ) ^ n)⁻¹ * (2 ^ (m : ℕ) * 2 ^ (n - wordLen m)) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) := by
  classical
  let g : ℕ → ℝ := fun m => ∑ _I : Interval n with _I.len = wordLen m ∧ x ∈ _I.sites, ((2 : ℝ) ^ n)⁻¹ * (2 ^ m * 2 ^ (n - wordLen m))
  have hg0 : ∀ m, n ≤ m → g m = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun I hI => ?_
    have h1 := (Finset.mem_filter.1 hI).2.1
    have h2 := I.first_add_len_le
    unfold wordLen at h1
    omega
  have hg : ∀ m, g m = ∑ a ∈ Finset.range n, if a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m) then (2 : ℝ) ^ ((m : ℤ) - (wordLen m : ℤ)) else 0 := by
    intro m
    have hk : 0 < wordLen m := by unfold wordLen; omega
    simp only [g]
    rw [← Finset.filter_filter, Finset.sum_filter, sum_interval_len hk]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a + wordLen m ≤ n
    · have e : x ∈ (Interval.ofStartLen a (wordLen m) hk h).sites ↔ x ∈ block n a (wordLen m) := by
        rw [mem_block, Interval.sites, Finset.mem_Icc, Fin.le_def, Fin.le_def, Interval.ofStartLen]
        simp only
        omega
      rw [dite_eq_left h]
      refine if_congr (e.trans (and_iff_right h).symm) ?_ rfl
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, show (2 : ℝ) ^ n = 2 ^ (n - wordLen m) * 2 ^ wordLen m by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp
    · rw [dite_eq_right h, ite_eq_right fun h' => h h'.1]
  have h1 : ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re = ∑ m ∈ Finset.range n, if 8 ≤ m then g m else 0 := by
    rw [wordProjSum, trace_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : 8 ≤ m
    · rw [ite_eq_left hm, hg]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : 8 ≤ m ∧ a + wordLen m ≤ n ∧ x ∈ block n a (wordLen m)
      · rw [dite_eq_left h, ite_eq_left h.2, trace_wordProjAt]
      · rw [dite_eq_right h, ite_eq_right fun h' => h ⟨hm, h'⟩, trace_zero, Complex.zero_re, mul_zero]
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun a _ => by rw [dite_eq_right fun h => hm h.1, trace_zero, Complex.zero_re, mul_zero]
  have h2 : ((2 : ℝ) ^ n)⁻¹ * (trace (wordProjSum x)).re = ∑' m : {m : ℕ // 8 ≤ m}, g m := by
    rw [h1, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    refine (tsum_eq_sum (f := fun m : {m : ℕ // 8 ≤ m} => g m) fun m hm => hg0 m ?_).symm
    by_contra hc
    exact hm (Finset.mem_subtype.2 (Finset.mem_range.2 (not_le.1 hc)))
  exact ⟨h2, h2 ▸ trace_wordProjSum_le x⟩

/-! ### The cut on a joint eigenspace of the word projections (lines 1715-1725) -/

/-- The site with value `x` is the first one of a variable pair `(s_j, -s_j)` of an occurring word. -/
def PairFirst (σ : Config n) (x : ℕ) : Prop :=
  ∃ (m a : ℕ) (h : a + wordLen m ≤ n), 8 ≤ m ∧ HasWord m a h σ ∧ ∃ j < m, a + 5 + 4 * j = x

/-- The site with value `x` lies in a variable pair of an occurring word. -/
def PairSite (σ : Config n) (x : ℕ) : Prop := PairFirst σ x ∨ ∃ y, y + 1 = x ∧ PairFirst σ y

theorem splitAt_iff_pairFirst {b : ℕ} {σ : Config n} : SplitAt b σ ↔ ∃ y, y + 1 = b ∧ PairFirst σ y :=
  ⟨fun ⟨m, a, h, hm, hw, j, hj, e⟩ => ⟨a + 5 + 4 * j, by omega, m, a, h, hm, hw, j, hj, rfl⟩,
    fun ⟨_, e, m, a, h, hm, hw, j, hj, e'⟩ => ⟨m, a, h, hm, hw, j, hj, by omega⟩⟩

/-- Two variable pairs of occurring words with a common site are the same pair of the same word. -/
theorem pair_unique {σ : Config n} {m a m' a' j j' : ℕ} {h : a + wordLen m ≤ n} {h' : a' + wordLen m' ≤ n} (hw : HasWord m a h σ) (hw' : HasWord m' a' h' σ)
    (hj : j < m) (hj' : j' < m') {x : ℕ} (hx : x = a + 5 + 4 * j ∨ x = a + 6 + 4 * j) (hx' : x = a' + 5 + 4 * j' ∨ x = a' + 6 + 4 * j') :
    m = m' ∧ a = a' ∧ j = j' := by
  have hk : wordLen m = 4 * m + 10 := rfl
  have hk' : wordLen m' = 4 * m' + 10 := rfl
  obtain ⟨rfl, rfl⟩ := hw.unique hw' (Finset.not_disjoint_iff.2 ⟨⟨x, by omega⟩, by rw [mem_block]; simp only; omega, by rw [mem_block]; simp only; omega⟩)
  exact ⟨rfl, rfl, by omega⟩

theorem PairFirst.not_succ {σ : Config n} {x : ℕ} (h : PairFirst σ x) : ¬PairFirst σ (x + 1) := by
  rintro ⟨m', a', h', -, hw', j', hj', e'⟩
  obtain ⟨m, a, h, -, hw, j, hj, e⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := pair_unique hw hw' hj hj' (x := x + 1) (by omega) (by omega)
  omega

/-- The two spins of a variable pair are opposite. -/
theorem PairFirst.spinN_succ {σ : Config n} {x : ℕ} (h : PairFirst σ x) : spinN σ (x + 1) = -spinN σ x := by
  obtain ⟨m, a, h, -, ⟨s, hs⟩, j, hj, rfl⟩ := h
  obtain ⟨-, h5, h6, -⟩ := spinN_word_group hs ⟨j, hj⟩
  simp only at h5 h6
  rw [show a + 5 + 4 * j + 1 = a + 6 + 4 * j by ring, h5, h6]

open Classical in
/-- The variable pairs to the left of the cut contribute zero to `M_b`, up to the first spin of the pair split by the cut (lines 1717-1720). -/
theorem sum_pairSites (σ : Config n) (b : ℕ) : ∑ x ∈ Finset.range b with PairSite σ x, spinN σ x = splitSpin b σ := by
  induction b with
  | zero =>
    have h : ¬SplitAt 0 σ := fun ⟨m, a, _, _, _, j, _, e⟩ => by omega
    rw [splitSpin, ite_eq_right h]; simp
  | succ b ih =>
    rw [Finset.sum_filter] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold splitSpin
    have e1 : SplitAt (b + 1) σ ↔ PairFirst σ b :=
      splitAt_iff_pairFirst.trans ⟨fun ⟨y, h, h'⟩ => (Nat.succ.inj h) ▸ h', fun h => ⟨b, rfl, h⟩⟩
    by_cases h1 : PairFirst σ b
    · have h2 : ¬SplitAt b σ := fun h => by
        obtain ⟨y, rfl, h3⟩ := splitAt_iff_pairFirst.1 h
        exact h3.not_succ h1
      rw [ite_eq_right h2, ite_eq_left (c := PairSite σ b) (Or.inl h1), ite_eq_left (e1.2 h1), zero_add, Nat.add_sub_cancel]
    · rw [ite_eq_right (c := SplitAt (b + 1) σ) fun h => h1 (e1.1 h)]
      by_cases h2 : SplitAt b σ
      · obtain ⟨y, rfl, h3⟩ := splitAt_iff_pairFirst.1 h2
        rw [ite_eq_left h2, ite_eq_left (c := PairSite σ (y + 1)) (Or.inr ⟨y, rfl, h3⟩), h3.spinN_succ, Nat.add_sub_cancel, add_neg_cancel]
      · rw [ite_eq_right h2, ite_eq_right (c := PairSite σ b), add_zero]
        rintro (h | h)
        · exact h1 h
        · exact h2 (splitAt_iff_pairFirst.2 h)

theorem hasWord_iff_of_pattern {σ τ : Config n} (h : wordPattern' σ = wordPattern' τ) {m a : ℕ} (hm : 8 ≤ m) (ha : a + wordLen m ≤ n) :
    HasWord m a ha σ ↔ HasWord m a ha τ := by
  have := congrFun h ⟨(m, a), hm, ha⟩
  exact wordPattern'_apply.symm.trans ((Bool.eq_iff_iff.1 this).trans wordPattern'_apply)

open Classical in
/-- Lines 1715-1720, for every word family. (1) `M_b` is the sum over the sites outside the variable pairs of the occurring words, plus the first
spin of the pair split by the cut, if there is one; each pair entirely to the left of the cut contributes zero. (2) At most one pair is split. (3) On a joint
eigenspace of the word projections (the configurations with one pattern of occurring words) the variable pairs, and in particular the split pair, are the same for all
configurations. (4) `H_n` joins only configurations with the same pattern that agree at all sites outside the variable pairs; so the first sum in (1) is conserved. -/
theorem leftMag_on_eigenspace (F : WordFamily) (γ : ℝ) (ω : Disorder n) (b : ℕ) :
    (∀ σ : Config n, leftMag b σ = ∑ x ∈ Finset.range b with ¬PairSite σ x, spinN σ x + (if SplitAt b σ then spinN σ (b - 1) else 0) ∧
        ∀ y, PairFirst σ y → spinN σ y + spinN σ (y + 1) = 0) ∧
      (∀ (σ : Config n) (m a j m' a' j' : ℕ) (h : a + wordLen m ≤ n) (h' : a' + wordLen m' ≤ n), HasWord m a h σ → HasWord m' a' h' σ →
        j < m → j' < m' → a + 6 + 4 * j = b → a' + 6 + 4 * j' = b → m = m' ∧ a = a' ∧ j = j') ∧
      (∀ σ τ : Config n, wordPattern' σ = wordPattern' τ → (∀ x, PairSite σ x ↔ PairSite τ x) ∧ (SplitAt b σ ↔ SplitAt b τ)) ∧
      ∀ σ τ : Config n, hamiltonian F.toW γ ω σ τ ≠ 0 → wordPattern' σ = wordPattern' τ ∧ (∀ x, ¬PairSite σ x → spinN σ x = spinN τ x) ∧
        ∑ x ∈ Finset.range b with ¬PairSite σ x, spinN σ x = ∑ x ∈ Finset.range b with ¬PairSite τ x, spinN τ x := by
  have h3 : ∀ σ τ : Config n, wordPattern' σ = wordPattern' τ → ∀ x, PairFirst σ x → PairFirst τ x :=
    fun σ τ h x ⟨m, a, ha, hm, hw, hj⟩ => ⟨m, a, ha, hm, (hasWord_iff_of_pattern h hm ha).1 hw, hj⟩
  have h3' : ∀ σ τ : Config n, wordPattern' σ = wordPattern' τ → ∀ x, PairSite σ x → PairSite τ x := by
    rintro σ τ h x (hx | ⟨y, e, hy⟩)
    · exact Or.inl (h3 σ τ h x hx)
    · exact Or.inr ⟨y, e, h3 σ τ h y hy⟩
  have hsite : ∀ σ τ : Config n, wordPattern' σ = wordPattern' τ → ∀ x, PairSite σ x ↔ PairSite τ x :=
    fun σ τ h x => ⟨h3' σ τ h x, h3' τ σ h.symm x⟩
  refine ⟨fun σ => ⟨?_, fun y hy => by rw [hy.spinN_succ, add_neg_cancel]⟩, ?_, fun σ τ h => ⟨hsite σ τ h, ?_⟩, fun σ τ h0 => ?_⟩
  · have := Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun x => PairSite σ x) (fun x => spinN σ x)
    rw [sum_pairSites] at this
    rw [leftMag, ← this, add_comm, splitSpin]
  · intro σ m a j m' a' j' h h' hw hw' hj hj' e e'
    exact pair_unique hw hw' hj hj' (x := b) (Or.inr e.symm) (Or.inr e'.symm)
  · rw [splitAt_iff_pairFirst, splitAt_iff_pairFirst]
    exact ⟨fun ⟨y, e, hy⟩ => ⟨y, e, h3 σ τ h y hy⟩, fun ⟨y, e, hy⟩ => ⟨y, e, h3 τ σ h.symm y hy⟩⟩
  · obtain ⟨c1, c2, c3⟩ := F.hamiltonian_conserves γ ω h0
    have hp : wordPattern' σ = wordPattern' τ := funext fun p => Bool.eq_iff_iff.2
      (wordPattern'_apply.trans ((c1 _ _ _).trans wordPattern'_apply.symm))
    have hs : ∀ x, ¬PairSite σ x → spinN σ x = spinN τ x := by
      intro x hx
      refine spinN_congr fun hxn => ?_
      by_cases hin : InWord σ ⟨x, hxn⟩
      · obtain ⟨m, a, h, hm, hw, hb⟩ := hin
        by_cases hf : a + 5 ≤ x ∧ x < a + 4 + 4 * m
        · have hk : wordLen m = 4 * m + 10 := rfl
          obtain ⟨t, ht⟩ := hw.letter
          obtain ⟨t', ht'⟩ := ((c1 m a h).1 hw).letter
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ x by omega)
          rw [ht i (by omega), ht' i (by omega)]
          have h4 : i % 4 = 0 ∨ i % 4 = 3 := by
            by_contra hc
            rcases (by omega : i % 4 = 1 ∨ i % 4 = 2) with h1 | h2
            · exact hx (Or.inl ⟨m, a, h, hm, hw, (i - 5) / 4, by omega, by omega⟩)
            · exact hx (Or.inr ⟨a + i - 1, by omega, m, a, h, hm, hw, (i - 6) / 4, by omega, by omega⟩)
          rcases h4 with h4 | h4
          · rw [letter_zero_mod h4 (by omega), letter_zero_mod h4 (by omega)]
          · rw [letter_three_mod h4 (by omega), letter_three_mod h4 (by omega)]
        · exact c3 m a h hm hw _ hb hf
      · exact c2 _ hin
    refine ⟨hp, hs, ?_⟩
    rw [Finset.filter_congr fun x _ => not_congr (hsite σ τ hp x)]
    refine Finset.sum_congr rfl fun x hx => hs x fun h => (Finset.mem_filter.1 hx).2 ((hsite σ τ hp x).1 h)

/-- Lines 1720-1725, for every word family, on the joint eigenspace with the pattern `e` of occurring words, `E_e` the projection onto it: either no
configuration there has a pair split by the cut, and then `M_b` is conserved on the space; or all have the same split pair, on the sites `b`, `b + 1` (values
`b - 1`, `b`), and then `τ_t(M_b) - M_b = τ_t(Z_b) - Z_b` on the space, so the norms there are equal and at most two. -/
theorem cut_on_eigenspace (F : WordFamily) (γ : ℝ) (ω : Disorder n) {b : ℕ} (hb : b ≤ n) (e : WordPlace n → Bool) :
    ((∀ σ : Config n, wordPattern' σ = e → ¬SplitAt b σ) ∧ Commute (leftZ n b * blockProj wordPattern' e) (hamiltonian F.toW γ ω) ∧
        ∀ t : ℝ, (heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b) * blockProj wordPattern' e = 0) ∨
      ((∃ m a j : ℕ, j < m ∧ a + 6 + 4 * j = b ∧ ∃ h : a + wordLen m ≤ n, ∀ σ : Config n, wordPattern' σ = e → HasWord m a h σ) ∧
        b < n ∧ ∃ hb' : b - 1 < n, ∀ t : ℝ,
        (heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b) * blockProj wordPattern' e =
            (heisenberg (hamiltonian F.toW γ ω) t (pauliZ ⟨b - 1, hb'⟩) - pauliZ ⟨b - 1, hb'⟩) * blockProj wordPattern' e ∧
          ‖(heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b) * blockProj wordPattern' e‖ =
            ‖(heisenberg (hamiltonian F.toW γ ω) t (pauliZ ⟨b - 1, hb'⟩) - pauliZ ⟨b - 1, hb'⟩) * blockProj wordPattern' e‖ ∧
          ‖(heisenberg (hamiltonian F.toW γ ω) t (pauliZ ⟨b - 1, hb'⟩) - pauliZ ⟨b - 1, hb'⟩) * blockProj wordPattern' e‖ ≤ 2) := by
  classical
  set H := hamiltonian F.toW γ ω with hHd
  set E : Op n := blockProj wordPattern' e with hE
  have hH : H.IsHermitian := (F.hamiltonian_isRealSymm γ ω).isHermitian
  have hEH : Commute E H := by
    refine commute_diagonal_of_mem (F.hamiltonian_mem_invariant (fun m a h σ τ _ hw => ?_) γ ω)
    have : wordPattern' σ = wordPattern' τ := funext fun p => Bool.eq_iff_iff.2
      (wordPattern'_apply.trans (hw.hasWord_iff.trans wordPattern'_apply.symm))
    rw [this]
  let C : Op n := diagonal fun σ => ((leftMag b σ - splitSpin b σ : ℝ) : ℂ)
  let S : Op n := diagonal fun σ => (splitSpin b σ : ℂ)
  have hC : Commute C H := commute_diagonal_of_mem (F.hamiltonian_mem_invariant
    (fun m a h σ τ hm hw => congrArg _ (hw.leftMag_sub_splitSpin hm b)) γ ω)
  have hM : leftZ n b = C + S := by
    rw [leftZ_eq_diagonal hb, diagonal_add]
    congr 1
    funext σ
    push_cast
    ring
  have hd : ∀ t, heisenberg H t (leftZ n b) - leftZ n b = heisenberg H t S - S := by
    intro t
    rw [hM, heisenberg_add, heisenberg_of_commute hC]
    abel
  by_cases hs : ∃ σ : Config n, wordPattern' σ = e ∧ SplitAt b σ
  · right
    obtain ⟨σ₀, h0, m, a, h, hm, hw, j, hj, hjb⟩ := hs
    have hk : wordLen m = 4 * m + 10 := rfl
    have hall : ∀ σ : Config n, wordPattern' σ = e → HasWord m a h σ := fun σ hσ => (hasWord_iff_of_pattern (h0.trans hσ.symm) hm h).1 hw
    have hb' : b - 1 < n := by omega
    have hSE : S * E = pauliZ ⟨b - 1, hb'⟩ * E := by
      rw [hE, blockProj, pauliZ, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext σ
      by_cases hσ : wordPattern' σ = e
      · have : splitSpin b σ = spin (σ ⟨b - 1, hb'⟩) := by
          rw [splitSpin, ite_eq_left ⟨m, a, h, hm, hall σ hσ, j, hj, hjb⟩, spinN, dite_eq_left hb']
        rw [this]; push_cast; rfl
      · rw [ite_eq_right hσ, mul_zero, mul_zero]
    have hkey : ∀ t, (heisenberg H t (leftZ n b) - leftZ n b) * E = (heisenberg H t (pauliZ ⟨b - 1, hb'⟩) - pauliZ ⟨b - 1, hb'⟩) * E := by
      intro t
      rw [hd, Matrix.sub_mul, Matrix.sub_mul, ← heisenberg_mul_of_commute hEH, ← heisenberg_mul_of_commute hEH, hSE]
    refine ⟨⟨m, a, j, hj, hjb, h, hall⟩, by omega, hb', fun t => ⟨hkey t, by rw [hkey], ?_⟩⟩
    calc _ ≤ ‖heisenberg H t (pauliZ ⟨b - 1, hb'⟩) - pauliZ ⟨b - 1, hb'⟩‖ * ‖E‖ := l2_opNorm_mul _ _
      _ ≤ (1 + 1) * 1 := mul_le_mul ((norm_sub_le _ _).trans (add_le_add ((norm_heisenberg_le hH t _).trans (norm_pauliZ_le _)) (norm_pauliZ_le _)))
          (norm_blockProj_le _ _) (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  · left
    push Not at hs
    have hSE : S * E = 0 := by
      rw [hE, blockProj, diagonal_mul_diagonal, ← diagonal_zero]
      congr 1
      funext σ
      by_cases hσ : wordPattern' σ = e
      · rw [splitSpin, ite_eq_right (hs σ hσ), Complex.ofReal_zero, zero_mul]
      · rw [ite_eq_right hσ, mul_zero]
    refine ⟨hs, ?_, fun t => ?_⟩
    · rw [hM, Matrix.add_mul, hSE, add_zero]
      exact hC.mul_left hEH
    · rw [hd, Matrix.sub_mul, ← heisenberg_mul_of_commute hEH, hSE, sub_zero]
      simp [heisenberg]

/-! ### The two rules at one length (lines 1774-1778) -/

theorem WordFamily.wordSum_ne_zero_iff (F : WordFamily) {ℓ : ℕ} : F.wordSum ℓ ≠ 0 ↔ ∃ j, F.j₀ ≤ j ∧ ℓ = wordLen (F.size j) := by
  refine ⟨fun h => by_contra fun hc => h (F.wordSum_eq_zero hc), ?_⟩
  rintro ⟨j, hj, hl⟩ h0
  have h8 := F.size_ge j hj
  have hl0 : 0 + ℓ ≤ ℓ := by omega
  rw [F.wordSum_eq hj hl, ← placeAt_self hl0 (wordTerm _ _), placeAt_wordTerm hl hl0] at h0
  subst hl
  obtain ⟨s, s', hs⟩ := exists_opV_ne_zero (m := F.size j) (by omega)
  have hwin : ∀ σ : Config (wordLen (F.size j)), window 0 hl0 σ = σ := fun σ => funext fun i => congrArg σ (Fin.ext (by simp))
  have h1 := congrFun (congrFun h0 (word s)) (word s')
  rw [wordAt_apply_word (fun x hx => absurd (by rw [mem_block]; omega) hx) (hwin (word s)) (hwin (word s'))] at h1
  exact hs h1

theorem WordFamily.bridgeSum_ne_zero_iff (F : WordFamily) {ℓ : ℕ} :
    F.bridgeSum ℓ ≠ 0 ↔ ∃ j r, F.j₀ ≤ j ∧ r ∈ F.dist j ∧ ℓ = wordLen (F.size j) + r := by
  refine ⟨fun h => by_contra fun hc => h (F.bridgeSum_eq_zero hc), ?_⟩
  rintro ⟨j, r, hj, hr, hl⟩ h0
  have h8 := F.size_ge j hj
  have hl0 : 0 + ℓ ≤ ℓ := by omega
  have ha : 0 + wordLen (F.size j) ≤ ℓ := by omega
  have hb : 0 + r + wordLen (F.size j) ≤ ℓ := by omega
  have hab : Disjoint (block ℓ 0 (wordLen (F.size j))) (block ℓ (0 + r) (wordLen (F.size j))) :=
    block_disjoint_of_le (by have := F.dist_ge hj hr; omega)
  rw [F.bridgeSum_eq hj hr hl, ← placeAt_self hl0 (bridgeTerm _ _ _), placeAt_bridgeTerm hr hl hl0] at h0
  have h1 : ∀ p, omegaSign (F.size j) p = 0 := by
    rintro ⟨s, t⟩
    let σ := glueTwo ℓ (F.size j) 0 (0 + r) ((s, t), fun _ => false)
    have h2 := congrFun (congrFun h0 σ) σ
    rw [bridgeAt_apply_word (fun _ _ => rfl) (window_glueTwo_left ha _) (window_glueTwo_right hb hab _) (window_glueTwo_left ha _)
      (window_glueTwo_right hb hab _)] at h2
    simpa [ketbra, vecMulVec_apply] using h2
  have h3 := braket_omegaSign (m := F.size j) (by omega)
  rw [show omegaSign (F.size j) = 0 from funext h1] at h3
  simp [braket] at h3

/-- Lines 1774-1778, first clause: in the fast family the word rule and the bridge rule first meet at the length
`4910 = 4 · 35² + 10 = (4 · 12² + 10) + 4324`, for every real `λ`. The norm bound and the orthogonality are `norm_fastW_le`, `wordSum_mul_bridgeSum`. -/
theorem fast_rules_meet (lam : ℝ) : IsLeast {ℓ : ℕ | (fastFamily lam).wordSum ℓ ≠ 0 ∧ (fastFamily lam).bridgeSum ℓ ≠ 0} 4910 := by
  constructor
  · refine ⟨(fastFamily lam).wordSum_ne_zero_iff.2 ⟨35, ?_, ?_⟩, (fastFamily lam).bridgeSum_ne_zero_iff.2 ⟨12, 4324, ?_, ?_, ?_⟩⟩
    · change 12 ≤ 35; norm_num
    · change 4910 = 4 * 35 ^ 2 + 10; norm_num
    · change 12 ≤ 12; norm_num
    · change 4324 ∈ Finset.Ico (2 ^ 12) (2 ^ (12 + 1)); rw [Finset.mem_Ico]; norm_num
    · change 4910 = 4 * 12 ^ 2 + 10 + 4324; norm_num
  · rintro ℓ ⟨h1, h2⟩
    obtain ⟨i, -, hi⟩ := (fastFamily lam).wordSum_ne_zero_iff.1 h1
    obtain ⟨j, r, hj, hr, hl⟩ := (fastFamily lam).bridgeSum_ne_zero_iff.1 h2
    have hj : 12 ≤ j := hj
    have hr : 2 ^ j ≤ r := (Finset.mem_Ico.1 hr).1
    have hi : ℓ = 4 * i ^ 2 + 10 := hi
    have hl : ℓ = 4 * j ^ 2 + 10 + r := hl
    have h3 : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
    have h4 : 12 ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hj 2
    have h5 : 35 ≤ i := by
      by_contra hc
      have : i ^ 2 ≤ 34 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h3 h4 this
      omega
    have h6 : 35 ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left h5 2
    norm_num at h6
    omega

end SpinCorrelations

end
