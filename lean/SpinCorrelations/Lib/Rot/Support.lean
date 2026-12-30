module

public import SpinCorrelations.Basis.A1
public import SpinCorrelations.Definitions
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! Operators supported in a set of sites form a `⋆`-subalgebra; disjoint supports commute. -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {S T : Finset (Fin n)}

/-- Configurations of the chain, seen as functions on the full set of sites. -/
def univConfigEquiv (n : ℕ) : (↥(Finset.univ : Finset (Fin n)) → Bool) ≃ Config n :=
  Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl Bool)

/-- `B ↦ B ⊗ 𝟙` as a homomorphism of `⋆`-algebras. -/
noncomputable def siteHom (S : Finset (Fin n)) : Matrix (S → Bool) (S → Bool) ℂ →⋆ₐ[ℂ] Op n :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (univConfigEquiv n)).toStarAlgHom.comp
    (TauCeti.QuantumSpin.inclusion (Finset.subset_univ S))

theorem onSites_eq_siteHom (S : Finset (Fin n)) (B : Matrix (S → Bool) (S → Bool) ℂ) :
    onSites S B = siteHom S B := by
  ext σ τ
  simp [siteHom, onSites, TauCeti.QuantumSpin.inclusion_apply, univConfigEquiv]
  rfl

theorem siteHom_injective (S : Finset (Fin n)) : Function.Injective (siteHom S) :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ (univConfigEquiv n)).injective.comp
    (TauCeti.QuantumSpin.inclusion_injective _)

theorem norm_onSites (S : Finset (Fin n)) (B : Matrix (S → Bool) (S → Bool) ℂ) :
    ‖onSites S B‖ = ‖B‖ := by
  rw [onSites_eq_siteHom]
  exact NonUnitalStarAlgHom.norm_map (siteHom S) (siteHom_injective S) B

/-- The algebra of the operators supported in `S`. -/
noncomputable def localAlgebra (S : Finset (Fin n)) : StarSubalgebra ℂ (Op n) := (siteHom S).range

theorem supportedIn_iff_mem {O : Op n} : SupportedIn S O ↔ O ∈ localAlgebra S := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, (onSites_eq_siteHom S B).symm⟩
  · rintro ⟨B, rfl⟩
    exact ⟨B, (onSites_eq_siteHom S B).symm⟩

namespace SupportedIn

variable {A B O : Op n}

theorem one : SupportedIn S (1 : Op n) := supportedIn_iff_mem.2 (one_mem _)

theorem zero : SupportedIn S (0 : Op n) := supportedIn_iff_mem.2 (zero_mem _)

theorem mul (hA : SupportedIn S A) (hB : SupportedIn S B) : SupportedIn S (A * B) :=
  supportedIn_iff_mem.2 (mul_mem (supportedIn_iff_mem.1 hA) (supportedIn_iff_mem.1 hB))

theorem add (hA : SupportedIn S A) (hB : SupportedIn S B) : SupportedIn S (A + B) :=
  supportedIn_iff_mem.2 (add_mem (supportedIn_iff_mem.1 hA) (supportedIn_iff_mem.1 hB))

theorem sub (hA : SupportedIn S A) (hB : SupportedIn S B) : SupportedIn S (A - B) :=
  supportedIn_iff_mem.2 (sub_mem (supportedIn_iff_mem.1 hA) (supportedIn_iff_mem.1 hB))

theorem neg (hA : SupportedIn S A) : SupportedIn S (-A) :=
  supportedIn_iff_mem.2 (neg_mem (supportedIn_iff_mem.1 hA))

theorem smul (c : ℂ) (hA : SupportedIn S A) : SupportedIn S (c • A) :=
  supportedIn_iff_mem.2 ((localAlgebra S).smul_mem (supportedIn_iff_mem.1 hA) c)

theorem conjTranspose (hA : SupportedIn S A) : SupportedIn S Aᴴ :=
  supportedIn_iff_mem.2 (star_mem (supportedIn_iff_mem.1 hA))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Op n} (h : ∀ i ∈ s, SupportedIn S (f i)) :
    SupportedIn S (∑ i ∈ s, f i) :=
  supportedIn_iff_mem.2 (sum_mem fun i hi => supportedIn_iff_mem.1 (h i hi))

/-- An operator supported in `S` is supported in every larger set. -/
theorem mono (hST : S ⊆ T) (hA : SupportedIn S A) : SupportedIn T A := by
  obtain ⟨B, rfl⟩ := hA
  refine ⟨TauCeti.QuantumSpin.inclusion hST B, ?_⟩
  rw [onSites_eq_siteHom, onSites_eq_siteHom]
  simp only [siteHom, StarAlgHom.comp_apply, TauCeti.QuantumSpin.inclusion_inclusion]

/-- Operators with disjoint supports commute. -/
theorem commute (hST : Disjoint S T) (hA : SupportedIn S A) (hB : SupportedIn T B) :
    Commute A B := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  rw [onSites_eq_siteHom, onSites_eq_siteHom]
  exact (TauCeti.QuantumSpin.commute_inclusion_inclusion (Finset.subset_univ S)
    (Finset.subset_univ T) hST A B).map (Matrix.reindexStarAlgEquiv ℂ ℂ (univConfigEquiv n))

/-- Entries between configurations that differ outside `S` vanish. -/
theorem apply_eq_zero (hA : SupportedIn S A) {σ τ : Config n} {x : Fin n} (hx : x ∉ S)
    (h : σ x ≠ τ x) : A σ τ = 0 := by
  obtain ⟨B, rfl⟩ := hA
  exact ite_eq_right fun h' => h (h' x hx)

/-- An entry depends only on the spins in `S`, as long as the spins outside agree. -/
theorem apply_congr (hA : SupportedIn S A) {σ τ σ' τ' : Config n} (h : ∀ x ∉ S, σ x = τ x)
    (h' : ∀ x ∉ S, σ' x = τ' x) (hσ : ∀ x ∈ S, σ x = σ' x) (hτ : ∀ x ∈ S, τ x = τ' x) :
    A σ τ = A σ' τ' := by
  obtain ⟨B, rfl⟩ := hA
  simp only [onSites]
  rw [ite_eq_left h, ite_eq_left h']
  congr 1 <;> funext x <;> simp [hσ x x.2, hτ x x.2]

end SupportedIn

/-- A matrix with the two properties of `SupportedIn.apply_eq_zero` and `SupportedIn.apply_congr` is supported in `S`. -/
theorem supportedIn_of_entries {A : Op n} (h0 : ∀ σ τ : Config n, ∀ x ∉ S, σ x ≠ τ x → A σ τ = 0)
    (h1 : ∀ σ τ σ' τ' : Config n, (∀ x ∉ S, σ x = τ x) → (∀ x ∉ S, σ' x = τ' x) →
      (∀ x ∈ S, σ x = σ' x) → (∀ x ∈ S, τ x = τ' x) → A σ τ = A σ' τ') : SupportedIn S A := by
  refine ⟨fun a b => A (fun x => if h : x ∈ S then a ⟨x, h⟩ else true)
    (fun x => if h : x ∈ S then b ⟨x, h⟩ else true), ?_⟩
  ext σ τ
  simp only [onSites]
  split_ifs with h
  · refine h1 _ _ _ _ h ?_ ?_ ?_ <;> intro x hx <;> simp [hx]
  · push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact h0 σ τ x hx hne

/-- A diagonal operator whose entries depend only on the spins in `S` is supported in `S`. -/
theorem supportedIn_diagonal {f : Config n → ℂ}
    (hf : ∀ σ τ : Config n, (∀ x ∈ S, σ x = τ x) → f σ = f τ) :
    SupportedIn S (diagonal f : Op n) := by
  refine supportedIn_of_entries (fun σ τ x _ h => ?_) fun σ τ σ' τ' h h' hσ hτ => ?_
  · exact diagonal_apply_ne _ fun e => h (congrFun e x)
  · by_cases e : σ = τ
    · have e' : σ' = τ' := by
        funext x
        by_cases hx : x ∈ S
        · rw [← hσ x hx, ← hτ x hx, e]
        · exact h' x hx
      subst e e'
      simp [hf σ σ' hσ]
    · have e' : σ' ≠ τ' := by
        intro e'
        apply e
        funext x
        by_cases hx : x ∈ S
        · rw [hσ x hx, hτ x hx, e']
        · exact h x hx
      rw [diagonal_apply_ne _ e, diagonal_apply_ne _ e']

theorem supportedIn_pauliZ {x : Fin n} (hx : x ∈ S) : SupportedIn S (pauliZ x : Op n) :=
  supportedIn_diagonal fun σ τ h => by rw [h x hx]

/-- Every operator is supported in the whole chain. -/
theorem supportedIn_univ (A : Op n) : SupportedIn Finset.univ A :=
  supportedIn_of_entries (fun _ _ x hx _ => absurd (Finset.mem_univ x) hx)
    fun σ τ σ' τ' _ _ hσ hτ => by
      rw [funext fun x => hσ x (Finset.mem_univ x), funext fun x => hτ x (Finset.mem_univ x)]

end SpinCorrelations
