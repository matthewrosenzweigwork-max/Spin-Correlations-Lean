module

public import SpinCorrelations.Lib.Chain.Moves
public import SpinCorrelations.Lib.Chain.WordCount
public import SpinCorrelations.Lib.Chain.Memory
public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.TotalZ_mulVec_eq_zero_iff

/-! # The joint eigenspaces of the word projections in the neutral sector (lines 306-311) -/

@[expose] public section

namespace SpinCorrelations

open Matrix

variable {n : ℕ}

open Classical in
/-- Which of the places carry a word. -/
noncomputable def wordPattern' (σ : Config n) : WordPlace n → Bool := fun p => decide (HasWord p.1.1 p.1.2 p.2.2 σ)

theorem wordPattern'_apply {σ : Config n} {p : WordPlace n} : wordPattern' σ p = true ↔ HasWord p.1.1 p.1.2 p.2.2 σ := by
  classical
  exact decide_eq_true_iff

/-- The first claim of lines 309-311: the `P_I` are diagonal in the spin basis with entries `0`, `1`; the space of a pattern consists of the
vectors carried by the neutral configurations with this pattern. -/
theorem mem_neutralWordSpace_iff {e : WordPlace n → Bool} {ψ : Config n → ℂ} :
    ψ ∈ neutralWordSpace n e ↔ ∀ σ, ψ σ ≠ 0 → magnetization σ = 0 ∧ wordPattern' σ = e := by
  classical
  unfold neutralWordSpace
  rw [Submodule.mem_inf, LinearMap.mem_ker, toLin'_apply, totalZ_mulVec_eq_zero_iff, Submodule.mem_iInf]
  have key : ∀ p : WordPlace n, ψ ∈ Module.End.eigenspace (toLin' (wordProjAt n p.1.1 p.1.2 p.2.2))
      (if e p then 1 else 0) ↔ ∀ σ, ψ σ ≠ 0 → wordPattern' σ p = e p := by
    intro p
    rw [Module.End.mem_eigenspace_iff, toLin'_apply, wordProjAt_eq_diagonal.1, funext_iff]
    refine forall_congr' fun σ => ?_
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : ψ σ = 0
    · simp [h0]
    · rw [mul_left_inj' h0]
      have h1 := wordPattern'_apply (σ := σ) (p := p)
      by_cases hw : HasWord p.1.1 p.1.2 p.2.2 σ
      · rw [ite_eq_left hw, h1.2 hw]
        cases e p <;> simp [h0]
      · have h2 : wordPattern' σ p = false := by
          rw [← Bool.not_eq_true]; exact fun h => hw (h1.1 h)
        rw [ite_eq_right hw, h2]
        cases e p <;> simp [h0]
  simp only [key]
  constructor
  · rintro ⟨h1, h2⟩ σ hσ
    exact ⟨by_contra fun h => hσ (h1 σ h), funext fun p => h2 p σ hσ⟩
  · intro h
    exact ⟨fun σ hM => by_contra fun h0 => hM (h σ h0).1, fun p σ h0 => congrFun (h σ h0).2 p⟩

/-- Lines 306-311: the spaces of the patterns are independent, and their sum is the neutral sector. -/
theorem neutralWordSpace_indep_sup (n : ℕ) : iSupIndep (neutralWordSpace n) ∧
    ⨆ e, neutralWordSpace n e = LinearMap.ker (toLin' (totalZ n)) := by
  classical
  constructor
  · rw [iSupIndep_def]
    intro e
    -- the vectors that vanish at the configurations of the pattern `e`
    let K : Submodule ℂ (Config n → ℂ) :=
      { carrier := {ψ | ∀ σ, wordPattern' σ = e → ψ σ = 0}
        add_mem' := fun h h' σ hσ => by rw [Pi.add_apply, h σ hσ, h' σ hσ, add_zero]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c ψ h σ hσ => by rw [Pi.smul_apply, h σ hσ, smul_zero] }
    have hK : ⨆ (e') (_ : e' ≠ e), neutralWordSpace n e' ≤ K := by
      refine iSup₂_le fun e' he' ψ hψ σ hσ => ?_
      by_contra h0
      exact he' ((mem_neutralWordSpace_iff.1 hψ σ h0).2.symm.trans hσ)
    refine Submodule.disjoint_def.2 fun ψ h1 h2 => funext fun σ => ?_
    by_contra h0
    exact h0 (hK h2 σ (mem_neutralWordSpace_iff.1 h1 σ h0).2)
  · refine le_antisymm (iSup_le fun e => inf_le_left) fun ψ hψ => ?_
    rw [LinearMap.mem_ker, toLin'_apply, totalZ_mulVec_eq_zero_iff] at hψ
    have h1 : ψ = ∑ σ, ψ σ • (Pi.single σ (1 : ℂ) : Config n → ℂ) := by
      funext τ
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    refine sum_mem fun σ _ => ?_
    by_cases hM : magnetization σ = 0
    · refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (wordPattern' σ) (mem_neutralWordSpace_iff.2 fun τ hτ => ?_))
      have : τ = σ := by
        by_contra h
        exact hτ (Pi.single_eq_of_ne h _)
      rw [this]
      exact ⟨hM, rfl⟩
    · rw [hψ σ hM, zero_smul]
      exact zero_mem _

/-- Lines 306-311, for every word family: `H_n` maps every such space into itself. -/
theorem WordFamily.hamiltonian_mem_neutralWordSpace (F : WordFamily) (γ : ℝ) (ω : Disorder n) (e : WordPlace n → Bool)
    {ψ : Config n → ℂ} (hψ : ψ ∈ neutralWordSpace n e) : hamiltonian F.toW γ ω *ᵥ ψ ∈ neutralWordSpace n e := by
  rw [mem_neutralWordSpace_iff] at hψ ⊢
  intro σ h0
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have h1 := left_ne_zero_of_mul hτ
  obtain ⟨h2, h3⟩ := hψ τ (right_ne_zero_of_mul hτ)
  refine ⟨(preservesMagnetization_iff.1 (F.hamiltonian_preservesMagnetization γ ω) _ _ h1).trans h2, ?_⟩
  rw [← h3]
  funext p
  exact Bool.eq_iff_iff.2 (wordPattern'_apply.trans
    (((F.hamiltonian_conserves γ ω h1).1 _ _ p.2.2).trans wordPattern'_apply.symm))

/-- Not in the paper: for `n` even there are neutral configurations with and without a word at a given place. -/
theorem exists_neutral_wordPattern (hn : Even n) (p : WordPlace n) (b : Bool) :
    ∃ σ : Config n, magnetization σ = 0 ∧ wordPattern' σ p = b := by
  classical
  have hle := p.2.2
  have h42 : 0 < wordLen p.1.1 := by unfold wordLen; omega
  cases b
  · obtain ⟨σ⟩ : Nonempty (NeutralConfig n) := by
      rw [← Fintype.card_pos_iff, card_neutralConfig hn]
      exact Nat.choose_pos (Nat.div_le_self n 2)
    by_cases hw : HasWord p.1.1 p.1.2 p.2.2 σ.1
    · refine ⟨fun x => !σ.1 x, ?_, ?_⟩
      · have h1 : magnetization (fun x => !σ.1 x) = -magnetization σ.1 := by
          unfold magnetization
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => (by decide : ∀ b, spin (!b) = -spin b) _
        rw [h1, σ.2, neg_zero]
      · rw [← Bool.not_eq_true, wordPattern'_apply]
        intro hw'
        obtain ⟨t, ht⟩ := hw.letter
        obtain ⟨t', ht'⟩ := hw'.letter
        have h1 := ht 0 h42
        have h2 := ht' 0 h42
        rw [letter_first (by norm_num)] at h1 h2
        rw [h1] at h2
        exact absurd h2 (by simp)
    · exact ⟨σ.1, σ.2, by rw [← Bool.not_eq_true, wordPattern'_apply]; exact hw⟩
  · have h1 := card_neutral_word_config (blockEmb hle) (by rwa [Fintype.card_fin])
    have h2 : 0 < Fintype.card {f : Fin n → Bool // (∃ s : SignVec p.1.1, (fun i => f (blockEmb hle i)) = word s) ∧
        ∑ x, spin (f x) = 0} := by
      rw [h1]
      exact Nat.mul_pos (by positivity) (Nat.choose_pos (Nat.div_le_self _ 2))
    obtain ⟨⟨σ, hσ, hM⟩⟩ := Fintype.card_pos_iff.1 h2
    exact ⟨σ, hM, wordPattern'_apply.2 hσ⟩

theorem neutralWordSpace_nontrivial (hn : Even n) (p : WordPlace n) (b : Bool) :
    ∃ e, e p = b ∧ neutralWordSpace n e ≠ ⊥ := by
  classical
  obtain ⟨σ, hM, hb⟩ := exists_neutral_wordPattern hn p b
  refine ⟨wordPattern' σ, hb, fun h => ?_⟩
  have h1 : (Pi.single σ (1 : ℂ) : Config n → ℂ) ∈ neutralWordSpace n (wordPattern' σ) := by
    refine mem_neutralWordSpace_iff.2 fun τ hτ => ?_
    have : τ = σ := by
      by_contra h
      exact hτ (Pi.single_eq_of_ne h _)
    rw [this]
    exact ⟨hM, rfl⟩
  rw [h, Submodule.mem_bot] at h1
  have := congrFun h1 σ
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

end SpinCorrelations

end
