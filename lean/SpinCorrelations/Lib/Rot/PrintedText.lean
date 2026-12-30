module

public import SpinCorrelations.Lib.Rot.Instance

/-! The sentence of lines 1126-1129 for the rotations of the chain, from `total_mulVec_ket_factorizes`, `rot_U` and `rot_mulVec_ket`. No theorem
uses this file. -/

@[expose] public section

namespace SpinCorrelations

open Matrix MeasureTheory

variable {n : ℕ} (F : WordFamily)

open Classical in
/-- Lines 1126-1129, for the rotations of the chain; `occ I σ` says that `σ` has a word on the word interval `I`. (1) `U_I|σ⟩ = |σ⟩` if `σ` has
no word on `I`. (2) The words of `σ` are pairwise disjoint. (3) `U|σ⟩` is the product over the words and the remaining sites: for every `τ`,
`⟨τ|U|σ⟩ = ∏_{I word of σ} ⟨τ_I σ_{I^c}|U_I|σ⟩ · ∏_{x in no word of σ} 1[τ_x = σ_x]`. (4) `U_I` in the factor of a word `I` is the rotation `rotU v t_I` on
`𝓚_m`, placed on `I`. -/
theorem WordFamily.rot_total_ket_factorizes (γ : ℝ) (ω : Disorder n) (σ : Config n) :
    (∀ I, (F.rot γ ω).occ I σ ↔ ∃ h : I.IsWordLength, HasWord (I.wordSize h) I.first (I.first_add_wordSize_le h) σ) ∧
    (∀ I, ¬(F.rot γ ω).occ I σ → (F.rot γ ω).U I *ᵥ ket σ = ket σ) ∧
    (∀ I J, (F.rot γ ω).occ I σ → (F.rot γ ω).occ J σ → I ≠ J → Disjoint I.sites J.sites) ∧
    (∀ τ : Config n, ((F.rot γ ω).total *ᵥ ket σ) τ =
      (∏ I : Interval n with (F.rot γ ω).occ I σ, (F.rot γ ω).U I (fun x => if x ∈ I.sites then τ x else σ x) σ) *
        ∏ x : Fin n with ∀ I, (F.rot γ ω).occ I σ → x ∉ I.sites, if τ x = σ x then 1 else 0) ∧
    ∀ (I : Interval n) (h : I.IsWordLength), (F.rot γ ω).U I = rotAt n (I.wordSize h) I.first (I.first_add_wordSize_le h)
      (rotU (effField γ ω (I.wordSize h) I.first (I.first_add_wordSize_le h)) (F.coef γ ω I)) := by
  obtain ⟨h1, h2, -⟩ := (F.rot γ ω).total_mulVec_ket_factorizes σ
  refine ⟨fun I => Iff.rfl, fun I hI => F.rot_mulVec_ket γ ω I σ fun h hw => hI ⟨h, hw⟩, h1, fun τ => ?_, fun I => (F.rot_U γ ω I).1⟩
  rw [h2 τ, mul_comm, Finset.prod_boole]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end SpinCorrelations
