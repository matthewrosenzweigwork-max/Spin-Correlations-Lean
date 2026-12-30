module

public import SpinCorrelations.Lib.Prob.SpectrumPair
public import SpinCorrelations.Lib.Prob.WordEvent
public import SpinCorrelations.Lib.Prob.FieldEvent
public import SpinCorrelations.Lib.Chain.OneWord
public import SpinCorrelations.Lib.Chain.RealSymm

/-! # One word at resonance: two close levels in a prescribed magnetization sector, and their probability -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory
open scoped Kronecker

variable (F : WordFamily)

/-- Lines 730-736 for a free word family and free `q`, `δ`. Let no bridge fit beside the word of index `j` on
`[a+1, a+k]`, let `ξ_I ≥ 1/2` and `|v_i| ≤ qT/(4m)` with `T = γ^k w_k`. If `2 T q^D < δ`, then for the magnetization `M` of
any configuration of the remaining spins `H_n` has two orthonormal eigenvectors of magnetization `M` with eigenvalues at
distance less than `δ`: `H_rest` has an eigenvector of magnetization `M`, and the words are neutral. -/
theorem exists_close_eigenvectors {j : ℕ} (hj : F.j₀ ≤ j) {n a : ℕ} (h : a + wordLen (F.size j) ≤ n)
    (hn : n ≤ 2 ^ F.ex j) {γ : ℝ} (hγ : 0 < γ) {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 2 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) * q ^ 2 ^ (F.size j - 1)) < δ)
    {ω : Disorder n} (hω : ω ∈ oneWordEvent γ (F.size j) a h
      (q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j)))
    (ρ₀ : RestConfig (block n a (wordLen (F.size j)))) :
    ∃ (φ ψ : Config n → ℂ) (E E' : ℝ), (∀ σ, magnetization σ ≠ restMag ρ₀ → φ σ = 0) ∧
      (∀ σ, magnetization σ ≠ restMag ρ₀ → ψ σ = 0) ∧ braket φ φ = 1 ∧ braket ψ ψ = 1 ∧ braket φ ψ = 0 ∧
      hamiltonian F.toW γ ω *ᵥ φ = (E : ℂ) • φ ∧ hamiltonian F.toW γ ω *ᵥ ψ = (E' : ℂ) • ψ ∧ |E - E'| < δ := by
  have hm : 8 ≤ F.size j := F.size_ge j hj
  set T := γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) with hT
  have hT0 : 0 < T := mul_pos (pow_pos hγ _) (F.wordWt_pos _)
  obtain ⟨hξ, hv⟩ := hω
  have hξ1 : wordAmplitude ω (F.size j) a h ≤ 1 := (ω (Sum.inr _)).2.2
  have ht : F.wordT γ ω j a h = T * wordAmplitude ω (F.size j) a h := rfl
  have ht0 : 0 < F.wordT γ ω j a h := by rw [ht]; exact mul_pos hT0 (by linarith)
  have ht4 : T / 4 ≤ F.wordT γ ω j a h := by rw [ht]; nlinarith
  have htT : F.wordT γ ω j a h ≤ T := by rw [ht]; exact mul_le_of_le_one_right hT0.le hξ1
  obtain ⟨Hr, hHr, hpres, hsplit⟩ := F.oneWord_split hj h hn γ ω
  obtain ⟨χ, E, hχ1, hχE, hχ0⟩ := exists_eigenvector_in_block hHr hpres ρ₀
  obtain ⟨σ, φ, ψ, hσ0, hσ, hφ1, hψ1, hφψ, hφ, hψ⟩ := exists_level_pair (by omega : 1 ≤ (F.size j)) ht0
    (fun i _ _ => by
      have := abs_signDot_le_of_field_event hq hT0.le hv ht4 (signSeq (F.size j) i)
      exact this.1.trans this.2)
    (inj_conjTranspose_mul (glueWord_injective h)) hsplit hχ1 hχE
  have hsup : ∀ (θ : SignVec (F.size j) → ℂ) (τ : Config n), magnetization τ ≠ restMag ρ₀ →
      (inj (glueWord n (F.size j) a) *ᵥ tensorVec θ χ) τ = 0 := by
    intro θ τ hτ
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [inj, tensorVec]
    by_cases hp : τ = glueWord n (F.size j) a p
    · rw [hχ0 p.2 (by rw [← magnetization_glueWord h p, ← hp]; exact hτ), mul_zero, mul_zero]
    · simp [hp]
  refine ⟨_, _, E + σ, E - σ, hsup φ, hsup ψ, hφ1, hψ1, hφψ, hφ, hψ, ?_⟩
  have h2 : E + σ - (E - σ) = 2 * σ := by ring
  rw [h2, abs_of_nonneg (by linarith)]
  refine lt_of_le_of_lt ?_ hδ
  have := mul_le_mul_of_nonneg_right htT (pow_nonneg hq (2 ^ ((F.size j) - 1)))
  linarith

/-- Lines 730-736, 753-756 and 262-264: under the hypotheses of `exists_close_eigenvectors`
(`q = e^{-2a-4}` and `δ = e^{-an}` in the paper) the gap of `H_n` is less than `δ`, and two levels at distance less
than `δ` lie in the sector of magnetization `M`, for the magnetization `M` of any configuration of the remaining spins; for
even `n` this can be `M = 0`, see `exists_restMag_eq_zero`. -/
theorem hasCloseLevels_of_event {j : ℕ} (hj : F.j₀ ≤ j) {n a : ℕ} (h : a + wordLen (F.size j) ≤ n)
    (hn : n ≤ 2 ^ F.ex j) {γ : ℝ} (hγ : 0 < γ) {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 2 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) * q ^ 2 ^ (F.size j - 1)) < δ)
    {ω : Disorder n} (hω : ω ∈ oneWordEvent γ (F.size j) a h
      (q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j)))
    (ρ₀ : RestConfig (block n a (wordLen (F.size j)))) :
    gap (hamiltonian F.toW γ ω) < δ ∧ HasCloseLevels (sectorPart (restMag ρ₀) (hamiltonian F.toW γ ω)) δ := by
  obtain ⟨φ, ψ, E, E', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_close_eigenvectors F hj h hn hγ hq hδ hω ρ₀
  have hH := (F.hamiltonian_isRealSymm γ ω).isHermitian
  exact ⟨(HasCloseLevels.of_orthonormal hH h3 h4 h5 h6 h7 h8).gap_lt,
    HasCloseLevels.sector_of_orthonormal hH h1 h2 h3 h4 h5 h6 h7 h8⟩

/-- An even number of spins has a configuration of magnetization zero (lines 753-754). -/
theorem exists_balanced {X : Type*} [Fintype X] [DecidableEq X] (h : Even (Fintype.card X)) :
    ∃ f : X → Bool, ∑ x, spin (f x) = 0 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (n := c)
    (by rw [Finset.card_univ]; omega)
  refine ⟨fun x => decide (x ∈ s), ?_⟩
  rw [← Finset.sum_add_sum_compl s, Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (by intro x hx; simp [hx, spin]),
    Finset.sum_congr rfl (s₁ := sᶜ) (g := fun _ => (-1 : ℤ))
      (by intro x hx; simp [Finset.mem_compl.1 hx, spin]), Finset.sum_const, Finset.sum_const,
    Finset.card_compl, hs, hc]
  simp

theorem card_rest_block {n a k : ℕ} (h : a + k ≤ n) : Fintype.card {x : Fin n // x ∉ block n a k} = n - k := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  congr 1
  have hinj : Function.Injective fun i : Fin k => (⟨a + (i : ℕ), by have := i.2; omega⟩ : Fin n) :=
    fun i i' hi => Fin.ext (by have := congrArg Fin.val hi; simp only at this; omega)
  have e : block n a k = Finset.univ.image fun i : Fin k => (⟨a + (i : ℕ), by have := i.2; omega⟩ : Fin n) := by
    ext x
    rw [mem_block, Finset.mem_image]
    constructor
    · intro hx; exact ⟨⟨x - a, by omega⟩, Finset.mem_univ _, Fin.ext (show a + ((x : ℕ) - a) = x by omega)⟩
    · rintro ⟨i, -, rfl⟩
      have := i.2
      change a ≤ a + (i : ℕ) ∧ a + (i : ℕ) < a + k
      omega
  rw [e, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem exists_restMag_eq_zero {n a m : ℕ} (h : a + wordLen m ≤ n) (hn : Even n) :
    ∃ ρ : RestConfig (block n a (wordLen m)), restMag ρ = 0 := by
  refine exists_balanced ?_
  rw [card_rest_block h]
  obtain ⟨c, hc⟩ := hn
  exact ⟨c - 2 * m - 5, by unfold wordLen at *; omega⟩

/-- Lines 737-741, for a free word family, free `q ∈ [0,1]` and `δ`: under the premises on the length
`P(g_n < δ) ≥ ½ (qT/(4m))^m`, and the same for the levels in one sector. -/
theorem half_mul_pow_le_prob_closeLevels {j : ℕ} (hj : F.j₀ ≤ j) {n a : ℕ} (h : a + wordLen (F.size j) ≤ n)
    (hn : n ≤ 2 ^ F.ex j) {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {q δ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hδ : 2 * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) * q ^ 2 ^ (F.size j - 1)) < δ)
    (ρ₀ : RestConfig (block n a (wordLen (F.size j)))) :
    1 / 2 * (q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j)) ^ F.size j ≤
        (disorderMeasure n).real {ω | gap (hamiltonian F.toW γ ω) < δ} ∧
      1 / 2 * (q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j)) ^ F.size j ≤
        (disorderMeasure n).real
          {ω | HasCloseLevels (sectorPart (restMag ρ₀) (hamiltonian F.toW γ ω)) δ} := by
  have hm : 8 ≤ F.size j := F.size_ge j hj
  have hT0 : 0 < γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) := mul_pos (pow_pos hγ _) (F.wordWt_pos _)
  have hT1 : γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j)) ≤ 1 :=
    (mul_le_of_le_one_left (F.wordWt_pos _).le (pow_le_one₀ hγ.le (by linarith))).trans (F.wordWt_le_one _)
  have hm' : (8 : ℝ) ≤ F.size j := by exact_mod_cast hm
  have hw : q * (γ ^ wordLen (F.size j) * F.wordWt (wordLen (F.size j))) / (4 * F.size j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := (mul_le_of_le_one_left hT0.le hq1).trans hT1
    linarith
  have hP := half_mul_pow_le_prob_oneWordEvent hγ.le hγ8 (F.size j) a h (by positivity) hw
  exact ⟨hP.trans (measureReal_mono fun ω hω => (hasCloseLevels_of_event F hj h hn hγ hq hδ hω ρ₀).1),
    hP.trans (measureReal_mono fun ω hω => (hasCloseLevels_of_event F hj h hn hγ hq hδ hω ρ₀).2)⟩

end SpinCorrelations

end
