module

public import SpinCorrelations.Lib.Chain.CutBlocks
public import SpinCorrelations.Lib.Chain.OneWord

/-! # The words and the parameters `v_j` of the fast family are those of the main family (lines 1770-1779) -/

@[expose] public section

namespace SpinCorrelations

open Matrix

/-- The part of the Hamiltonian with the fields and the terms of lengths at most two: `∑_x h_x Z_x + ∑_{|I| ≤ 2} γ^{|I|} ξ_I W_I`. -/
noncomputable def shortPart (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n :=
  ∑ x, (field ω x : ℂ) • pauliZ x + ∑ I : Interval n with I.len ≤ 2, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)

/-- The terms of lengths at most two of both families, for every real `λ`: `W_1 = Z`, `W_2 = Z ⊗ Z` (and `W_0 = 0`, a length that does not occur). -/
theorem family_short_terms (lam : ℝ) :
    (∀ ℓ ≤ 2, mainW lam ℓ = clW ℓ) ∧ (∀ ℓ ≤ 2, fastW lam ℓ = clW ℓ) ∧ clW 1 = pauliZ 0 ∧ clW 2 = pauliZ 0 * pauliZ 1 := by
  refine ⟨fun ℓ h => ?_, fun ℓ h => ?_, rfl, rfl⟩ <;>
  · match ℓ, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

theorem shortPart_eq_clOp {W : Interaction} (hW : ∀ ℓ ≤ 2, W ℓ = clW ℓ) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    shortPart W γ ω = clOp γ ω := by
  unfold shortPart clOp hamiltonian
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : I.len ≤ 2
  · rw [ite_eq_left h, hW _ h]
  · rw [ite_eq_right h]
    have h0 : clW I.len = 0 := by
      generalize I.len = ℓ at h
      match ℓ, h with
      | 0, h => exact absurd (by omega) h
      | 1, h => exact absurd (by omega) h
      | 2, h => exact absurd (by omega) h
      | ℓ + 3, _ => rfl
    rw [h0, Interval.place, placeAt_zero, smul_zero]

/-- `v` is the vector of parameters of the word interval with `a` sites to its left for the interaction `W`, (2.16), lines 663-677: replacing the word `w_m(s')` by `w_m(s)`
there changes the diagonal entry of the terms of lengths at most two by `s·v - s'·v`. -/
def IsWordField (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) (v : Fin m → ℝ) : Prop :=
  ∀ (σ τ : Config n) (s s' : SignVec m), (∀ x, x ∉ block n a (wordLen m) → σ x = τ x) → window a h σ = word s → window a h τ = word s' →
    shortPart W γ ω σ σ - shortPart W γ ω τ τ = ((signDot s v - signDot s' v : ℝ) : ℂ)

theorem isWordField_effField {W : Interaction} (hW : ∀ ℓ ≤ 2, W ℓ = clW ℓ) (γ : ℝ) {n : ℕ} (ω : Disorder n) {m a : ℕ} (h : a + wordLen m ≤ n) :
    IsWordField W γ ω m a h (effField γ ω m a h) := by
  intro σ τ s s' hst hs hs'
  rw [shortPart_eq_clOp hW, clOp_eq_diagonal, diagonal_apply_eq, diagonal_apply_eq, ← clEnergy_sub γ ω hst hs hs', Complex.ofReal_sub]

/-- The parameters are determined by the interaction and the realization. -/
theorem IsWordField.unique {W : Interaction} {γ : ℝ} {n : ℕ} {ω : Disorder n} {m a : ℕ} {h : a + wordLen m ≤ n} {v v' : Fin m → ℝ}
    (hv : IsWordField W γ ω m a h v) (hv' : IsWordField W γ ω m a h v') : v = v' := by
  funext i
  let ρ : RestConfig (block n a (wordLen m)) := fun _ => false
  let s : SignVec m := fun _ => true
  let s' : SignVec m := Function.update s i false
  have hoff : ∀ x, x ∉ block n a (wordLen m) → glueWord n m a (s, ρ) x = glueWord n m a (s', ρ) x := fun x hx => by
    rw [glueWord_of_notMem _ hx, glueWord_of_notMem _ hx]
  have h1 := hv _ _ s s' hoff (window_glueWord h _) (window_glueWord h _)
  have h2 := hv' _ _ s s' hoff (window_glueWord h _) (window_glueWord h _)
  have h3 : signDot s v - signDot s' v = signDot s v' - signDot s' v' := by exact_mod_cast h1.symm.trans h2
  have e : ∀ u : Fin m → ℝ, signDot s u - signDot s' u = 2 * u i := by
    intro u
    unfold signDot
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [s, s', Function.update_self, spin]; norm_num; ring
    · intro k _ hk
      simp only [s, s', Function.update_of_ne hk, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [e, e] at h3
  linarith

/-- Lines 1770-1779, 1837-1839, all parts, for all real `λ`, `γ` and every realization. (1) The word sizes `j²`, `j ≥ 12`, of the fast family are among the sizes
`m ≥ 8` of `W`; two words of the fast family on overlapping intervals are equal; products of operators on two different overlapping word intervals vanish; every `P_I` commutes
with `H_n` (lines 639-649). (2) The terms of lengths one and two are `Z` and `Z ⊗ Z` for both families. (3) So the parameters `v_j` are unchanged: for every word interval `effField` is the
one and only vector of parameters of the main family, and the one and only vector of parameters of the fast family. -/
theorem fast_words_complete (lam γ : ℝ) {n : ℕ} (ω : Disorder n) :
    ((∀ j, 12 ≤ j → 8 ≤ j ^ 2 ∧ (fastFamily lam).size j = j ^ 2) ∧
      (∀ (i j a a' : ℕ) (h : a + wordLen (i ^ 2) ≤ n) (h' : a' + wordLen (j ^ 2) ≤ n) (σ : Config n), 12 ≤ i → 12 ≤ j →
        HasWord (i ^ 2) a h σ → HasWord (j ^ 2) a' h' σ →
          ¬Disjoint (block n a (wordLen (i ^ 2))) (block n a' (wordLen (j ^ 2))) → i = j ∧ a = a') ∧
      (∀ (i j a a' : ℕ) (h : a + wordLen (i ^ 2) ≤ n) (h' : a' + wordLen (j ^ 2) ≤ n), ¬(i = j ∧ a = a') →
          ¬Disjoint (block n a (wordLen (i ^ 2))) (block n a' (wordLen (j ^ 2))) →
          ∀ (A : Matrix (SignVec (i ^ 2)) (SignVec (i ^ 2)) ℂ) (B : Matrix (SignVec (j ^ 2)) (SignVec (j ^ 2)) ℂ),
            wordAt n (i ^ 2) a h A * wordAt n (j ^ 2) a' h' B = 0) ∧
      ∀ (m a : ℕ) (h : a + wordLen m ≤ n), Commute (wordProjAt n m a h) (hamiltonian (fastW lam) γ ω)) ∧
    (mainW lam 1 = pauliZ 0 ∧ fastW lam 1 = pauliZ 0 ∧ mainW lam 2 = pauliZ 0 * pauliZ 1 ∧ fastW lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ (m a : ℕ) (h : a + wordLen m ≤ n) (v : Fin m → ℝ),
      (IsWordField (mainW lam) γ ω m a h v ↔ v = effField γ ω m a h) ∧ (IsWordField (fastW lam) γ ω m a h v ↔ v = effField γ ω m a h) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := fast_words (n := n) lam γ ω
  obtain ⟨g1, g2, -, -⟩ := family_short_terms lam
  refine ⟨⟨h1, h2, h3, h4⟩, ⟨rfl, rfl, rfl, rfl⟩, fun m a h v => ⟨⟨fun hv => ?_, ?_⟩, ⟨fun hv => ?_, ?_⟩⟩⟩
  · exact hv.unique (isWordField_effField g1 γ ω h)
  · rintro rfl; exact isWordField_effField g1 γ ω h
  · exact hv.unique (isWordField_effField g2 γ ω h)
  · rintro rfl; exact isWordField_effField g2 γ ω h

end SpinCorrelations

end
