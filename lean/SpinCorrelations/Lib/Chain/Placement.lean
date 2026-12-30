module

public import SpinCorrelations.Lib.Chain.Glue
public import SpinCorrelations.Lib.Rot.Support
public import SpinCorrelations.Definitions

/-!
# Translates of operators

`placeAt n a h` is a homomorphism of `⋆`-algebras, isometric, with values in the operators supported on the block of
`ℓ` sites with `a` sites to its left; two placements compose.
-/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The spins on a block are a configuration of a chain of `ℓ` sites. -/
def blockEquiv {n a ℓ : ℕ} (h : a + ℓ ≤ n) : (block n a ℓ → Bool) ≃ Config ℓ where
  toFun f i := f ⟨⟨a + i, by omega⟩, by simp⟩
  invFun g x := g ⟨(x : Fin n) - a, by have := mem_block.1 x.2; omega⟩
  left_inv f := by
    funext x
    have := mem_block.1 x.2
    simp only
    congr 1
    apply Subtype.ext
    apply Fin.ext
    simp only
    omega
  right_inv g := by
    funext i
    simp only
    congr 1
    apply Fin.ext
    simp

/-- `placeAt` as a homomorphism of `⋆`-algebras. -/
noncomputable def placeHom {n a ℓ : ℕ} (h : a + ℓ ≤ n) : Op ℓ →⋆ₐ[ℂ] Op n :=
  (siteHom (block n a ℓ)).comp (Matrix.reindexStarAlgEquiv ℂ ℂ (blockEquiv h).symm).toStarAlgHom

theorem placeAt_eq_onSites {n a ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) :
    placeAt n a h A = onSites (block n a ℓ) (A.submatrix (blockEquiv h) (blockEquiv h)) := by
  ext σ τ
  have hc : (∀ x : Fin n, (x : ℕ) < a ∨ a + ℓ ≤ x → σ x = τ x) ↔ ∀ x, x ∉ block n a ℓ → σ x = τ x := by
    refine forall_congr' fun x => ?_
    rw [mem_block]
    constructor
    · intro h1 h2; exact h1 (by omega)
    · intro h1 h2; exact h1 (by omega)
  simp only [placeAt, onSites, hc]
  rfl

theorem placeAt_eq_placeHom {n a ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) : placeAt n a h A = placeHom h A := by
  rw [placeAt_eq_onSites, onSites_eq_siteHom]
  rfl

theorem supportedIn_placeAt {n a ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) :
    SupportedIn (block n a ℓ) (placeAt n a h A) := ⟨_, placeAt_eq_onSites h A⟩

theorem Interval.sites_eq_block {n : ℕ} (I : Interval n) : I.sites = block n I.first I.len := by
  ext x
  have h2 : (I.first : ℕ) ≤ I.last := I.le
  simp only [Interval.sites, Finset.mem_Icc, mem_block, Interval.len, Fin.le_def]
  omega

section Algebra

variable {n a ℓ : ℕ} (h : a + ℓ ≤ n)

theorem placeAt_mul (A B : Op ℓ) : placeAt n a h (A * B) = placeAt n a h A * placeAt n a h B := by
  simp only [placeAt_eq_placeHom, map_mul]

theorem placeAt_add (A B : Op ℓ) : placeAt n a h (A + B) = placeAt n a h A + placeAt n a h B := by
  simp only [placeAt_eq_placeHom, map_add]

theorem placeAt_sub (A B : Op ℓ) : placeAt n a h (A - B) = placeAt n a h A - placeAt n a h B := by
  simp only [placeAt_eq_placeHom, map_sub]

theorem placeAt_smul (c : ℂ) (A : Op ℓ) : placeAt n a h (c • A) = c • placeAt n a h A := by
  simp only [placeAt_eq_placeHom, map_smul]

theorem placeAt_zero : placeAt n a h (0 : Op ℓ) = 0 := by
  simp only [placeAt_eq_placeHom, map_zero]

theorem placeAt_one : placeAt n a h (1 : Op ℓ) = 1 := by
  simp only [placeAt_eq_placeHom, map_one]

theorem placeAt_sum {ι : Type*} (s : Finset ι) (f : ι → Op ℓ) :
    placeAt n a h (∑ i ∈ s, f i) = ∑ i ∈ s, placeAt n a h (f i) := by
  simp only [placeAt_eq_placeHom, map_sum]

theorem conjTranspose_placeAt (A : Op ℓ) : (placeAt n a h A)ᴴ = placeAt n a h Aᴴ := by
  simp only [placeAt_eq_placeHom, ← star_eq_conjTranspose, map_star]

theorem norm_placeAt (A : Op ℓ) : ‖placeAt n a h A‖ = ‖A‖ := by
  rw [placeAt_eq_placeHom]
  refine NonUnitalStarAlgHom.norm_map (placeHom h) ?_ A
  exact (siteHom_injective _).comp (Matrix.reindexStarAlgEquiv ℂ ℂ (blockEquiv h).symm).injective

theorem placeAt_diagonal (d : Config ℓ → ℂ) :
    placeAt n a h (diagonal d) = diagonal fun σ => d (window a h σ) := by
  ext σ τ
  by_cases hst : σ = τ
  · subst hst; simp [placeAt]
  · rw [diagonal_apply_ne _ hst, placeAt]
    split_ifs with hc
    · refine diagonal_apply_ne _ fun hw => hst (funext fun x => ?_)
      by_cases hx : (x : ℕ) < a ∨ a + ℓ ≤ x
      · exact hc x hx
      · have := congrFun hw ⟨x - a, by omega⟩
        simp only [window] at this
        have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at this
    · rfl

end Algebra

theorem window_window {n a ℓ b k : ℕ} (h : a + ℓ ≤ n) (h' : b + k ≤ ℓ) (σ : Config n) :
    window b h' (window a h σ) = window (a + b) (by omega) σ := by
  funext i
  simp only [window]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- Placing in a block and then in the chain is one placement. -/
theorem placeAt_placeAt {n a ℓ b k : ℕ} (h : a + ℓ ≤ n) (h' : b + k ≤ ℓ) (A : Op k) :
    placeAt n a h (placeAt ℓ b h' A) = placeAt n (a + b) (by omega) A := by
  ext σ τ
  simp only [placeAt, window_window]
  by_cases h1 : ∀ x : Fin n, (x : ℕ) < a + b ∨ a + b + k ≤ x → σ x = τ x
  · rw [ite_eq_left h1, ite_eq_left fun x hx => h1 x (by omega), ite_eq_left]
    intro y hy
    exact h1 _ (by simp only; omega)
  · rw [ite_eq_right h1]
    split_ifs with h2 h3
    · refine absurd (fun x hx => ?_) h1
      by_cases hx' : (x : ℕ) < a ∨ a + ℓ ≤ x
      · exact h2 x hx'
      · have := h3 ⟨x - a, by omega⟩ (by simp only; omega)
        simp only [window] at this
        have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at this
    · rfl
    · rfl

end SpinCorrelations

end
