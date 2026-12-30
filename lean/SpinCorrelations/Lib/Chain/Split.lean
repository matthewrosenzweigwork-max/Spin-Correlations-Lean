module

public import SpinCorrelations.Lib.Chain.WordAt
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Operators on a subspace `𝓧 ⊗ 𝓗_rest` of the chain

For an injection `ι : X × R → Config n` the matrix `inj ι` is an isometry onto the span of the configurations `ι (x, ρ)`. This file
says when an operator `A` maps this span to itself and acts there as `M ⊗ 1` or as `1 ⊗ B`. It is the common part of the
one-word and the two-word reduction (lines 725-730, 1323-1329).
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

variable {κ X R : Type*} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  {f : X × R → κ}

omit [DecidableEq X] in
/-- `A` acts as `M ⊗ 1` if its entries leave the rest index unchanged. -/
theorem mul_inj_eq_kronecker_one (hf : Function.Injective f) {A : Matrix κ κ ℂ} {M : Matrix X X ℂ}
    (h0 : ∀ σ x ρ, A σ (f (x, ρ)) ≠ 0 → ∃ x', σ = f (x', ρ)) (h1 : ∀ x x' ρ, A (f (x', ρ)) (f (x, ρ)) = M x' x) :
    A * inj f = inj f * (M ⊗ₖ (1 : Matrix R R ℂ)) := by
  ext σ ⟨x, ρ⟩
  rw [mul_inj_apply]
  by_cases hσ : ∃ p, σ = f p
  · obtain ⟨⟨x', ρ'⟩, rfl⟩ := hσ
    rw [inj_mul_apply hf, kroneckerMap_apply]
    by_cases hρ : ρ' = ρ
    · subst hρ; rw [h1, Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply_ne hρ, mul_zero]
      by_contra hc
      obtain ⟨x'', hx⟩ := h0 _ _ _ hc
      exact hρ (congrArg Prod.snd (hf hx))
  · rw [inj_mul_apply_eq_zero _ fun p hp => hσ ⟨p, hp⟩]
    by_contra hc
    obtain ⟨x', hx⟩ := h0 _ _ _ hc
    exact hσ ⟨_, hx⟩

omit [DecidableEq R] in
/-- `A` acts as `1 ⊗ B` if its entries leave the first index unchanged and do not depend on it. -/
theorem mul_inj_eq_one_kronecker (hf : Function.Injective f) {A : Matrix κ κ ℂ} {B : Matrix R R ℂ}
    (h0 : ∀ σ x ρ, A σ (f (x, ρ)) ≠ 0 → ∃ ρ', σ = f (x, ρ')) (h1 : ∀ x ρ ρ', A (f (x, ρ')) (f (x, ρ)) = B ρ' ρ) :
    A * inj f = inj f * ((1 : Matrix X X ℂ) ⊗ₖ B) := by
  ext σ ⟨x, ρ⟩
  rw [mul_inj_apply]
  by_cases hσ : ∃ p, σ = f p
  · obtain ⟨⟨x', ρ'⟩, rfl⟩ := hσ
    rw [inj_mul_apply hf, kroneckerMap_apply]
    by_cases hx : x' = x
    · subst hx; rw [h1, Matrix.one_apply_eq, one_mul]
    · rw [Matrix.one_apply_ne hx, zero_mul]
      by_contra hc
      obtain ⟨ρ'', hx'⟩ := h0 _ _ _ hc
      exact hx (congrArg Prod.fst (hf hx'))
  · rw [inj_mul_apply_eq_zero _ fun p hp => hσ ⟨p, hp⟩]
    by_contra hc
    obtain ⟨ρ', hx⟩ := h0 _ _ _ hc
    exact hσ ⟨_, hx⟩

/-- A diagonal operator whose entry at `f (x, ρ)` is `g x + e ρ` acts as `diag g ⊗ 1 + 1 ⊗ diag e`. -/
theorem diagonal_mul_inj (hf : Function.Injective f) {d : κ → ℂ} {g : X → ℂ} {e : R → ℂ}
    (h : ∀ x ρ, d (f (x, ρ)) = g x + e ρ) :
    diagonal d * inj f = inj f * (diagonal g ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix X X ℂ) ⊗ₖ diagonal e) := by
  ext σ ⟨x, ρ⟩
  rw [mul_inj_apply]
  by_cases hσ : ∃ p, σ = f p
  · obtain ⟨⟨x', ρ'⟩, rfl⟩ := hσ
    rw [inj_mul_apply hf, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
    by_cases hp : ((x', ρ') : X × R) = (x, ρ)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp [h]
    · rw [diagonal_apply_ne _ fun hc => hp (hf hc)]
      by_cases hx : x' = x
      · have hρ : ρ' ≠ ρ := fun hc => hp (by rw [hx, hc])
        simp [hρ]
      · simp [hx]
  · rw [inj_mul_apply_eq_zero _ fun p hp => hσ ⟨p, hp⟩, diagonal_apply_ne _ fun hc => hσ ⟨_, hc⟩]

/-- The operators that map the span of the `f (x, ρ)` to itself and act there on the rest only. -/
def restSubmodule (f : X × R → κ) : Submodule ℂ (Matrix κ κ ℂ) where
  carrier := {A | ∃ B : Matrix R R ℂ, A * inj f = inj f * ((1 : Matrix X X ℂ) ⊗ₖ B)}
  add_mem' := by
    rintro A A' ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨B + B', by rw [Matrix.add_mul, h, h', kronecker_add, Matrix.mul_add]⟩
  zero_mem' := ⟨0, by rw [Matrix.zero_mul, kronecker_zero, Matrix.mul_zero]⟩
  smul_mem' := by
    rintro c A ⟨B, h⟩
    exact ⟨c • B, by rw [Matrix.smul_mul, h, kronecker_smul, Matrix.mul_smul]⟩

omit [DecidableEq R] in
/-- An operator that vanishes on the span belongs to `restSubmodule`. -/
theorem mem_restSubmodule_of_zero {A : Matrix κ κ ℂ} (h : ∀ σ p, A σ (f p) = 0) : A ∈ restSubmodule f :=
  ⟨0, by
    ext σ p
    rw [mul_inj_apply, h, kronecker_zero, Matrix.mul_zero]
    rfl⟩

omit [DecidableEq R] in
theorem mem_restSubmodule_of [Nonempty X] (hf : Function.Injective f) {A : Matrix κ κ ℂ}
    (h0 : ∀ σ x ρ, A σ (f (x, ρ)) ≠ 0 → ∃ ρ', σ = f (x, ρ'))
    (h1 : ∀ x x' ρ ρ', A (f (x, ρ')) (f (x, ρ)) = A (f (x', ρ')) (f (x', ρ))) : A ∈ restSubmodule f :=
  ⟨fun ρ' ρ => A (f (Classical.arbitrary X, ρ')) (f (Classical.arbitrary X, ρ)),
    mul_inj_eq_one_kronecker hf h0 fun x ρ ρ' => h1 x _ ρ ρ'⟩

/-- If a Hermitian operator `H` acts on the span as `G ⊗ 1 + 1 ⊗ B` with `G` Hermitian, then `B` is Hermitian; if the entries
of `H` between two indices of the rest vanish, so do those of `B`. -/
theorem isHermitian_rest [Nonempty X] (hf : Function.Injective f) {H : Matrix κ κ ℂ} (hH : H.IsHermitian)
    {G : Matrix X X ℂ} (hG : G.IsHermitian) {B : Matrix R R ℂ}
    (h : H * inj f = inj f * (G ⊗ₖ (1 : Matrix R R ℂ) + (1 : Matrix X X ℂ) ⊗ₖ B)) :
    B.IsHermitian ∧ ∀ x ρ ρ', ρ ≠ ρ' → B ρ ρ' = H (f (x, ρ)) (f (x, ρ')) := by
  have key : ∀ x ρ ρ', H (f (x, ρ)) (f (x, ρ')) = G x x * (1 : Matrix R R ℂ) ρ ρ' + B ρ ρ' := by
    intro x ρ ρ'
    have := congrFun (congrFun h (f (x, ρ))) (x, ρ')
    rw [mul_inj_apply, inj_mul_apply hf, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul] at this
    exact this
  refine ⟨?_, fun x ρ ρ' hρ => by rw [key, Matrix.one_apply_ne hρ, mul_zero, zero_add]⟩
  ext ρ ρ'
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 := key x ρ ρ'
  have h2 := key x ρ' ρ
  have h3 := hH.apply (f (x, ρ)) (f (x, ρ'))
  have h4 := hG.apply x x
  rw [h1, h2, star_add, star_mul', h4] at h3
  rw [conjTranspose_apply]
  have h5 : star ((1 : Matrix R R ℂ) ρ' ρ) = (1 : Matrix R R ℂ) ρ ρ' := by
    by_cases hc : ρ = ρ'
    · subst hc; simp
    · rw [Matrix.one_apply_ne hc, Matrix.one_apply_ne fun h => hc h.symm, star_zero]
  rw [h5] at h3
  exact add_left_cancel h3

end SpinCorrelations

end
