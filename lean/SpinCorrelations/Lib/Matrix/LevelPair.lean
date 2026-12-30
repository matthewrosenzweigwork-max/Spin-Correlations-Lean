module

public import SpinCorrelations.Lib.Matrix.Doublet
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Two levels of a chain from one word and a rest: `H J = J (K ⊗ 1 + 1 ⊗ H_rest)` (lines 730-736). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- Two members of the multiset of eigenvalues belong to two different vectors of the eigenbasis. -/
theorem exists_ne_eigenvalues_of_le_roots {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ}
    (h : (({a, b} : Multiset ℝ).map Complex.ofReal) ≤ A.charpoly.roots) : ∃ i j, i ≠ j ∧ hA.eigenvalues i = a ∧ hA.eigenvalues j = b := by
  rw [hA.roots_charpoly_eq_eigenvalues] at h
  have h1 : ((a : ℂ) ::ₘ {(b : ℂ)}) ≤ Finset.univ.val.map (RCLike.ofReal ∘ hA.eigenvalues) := h
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h1 (Multiset.mem_cons_self _ _))
  have h2 : (Finset.univ : Finset ι).val = i ::ₘ (Finset.univ.val.erase i) := (Multiset.cons_erase (Finset.mem_univ i)).symm
  rw [h2, Multiset.map_cons, hi, Multiset.cons_le_cons_iff, Multiset.singleton_le] at h1
  obtain ⟨j, hj, hj'⟩ := Multiset.mem_map.1 h1
  have hij : j ≠ i := fun e => by
    have h3 := (Finset.univ : Finset ι).nodup
    rw [e] at hj
    exact h3.notMem_erase hj
  exact ⟨i, j, hij.symm, Complex.ofReal_injective hi, Complex.ofReal_injective hj'⟩

theorem braket_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i j : ι) :
    braket ⇑(hA.eigenvectorBasis i) ⇑(hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  exact this

/-- The product vector `φ ⊗ χ`. -/
def tensorVec {α β : Type*} (φ : α → ℂ) (χ : β → ℂ) : α × β → ℂ := fun p => φ p.1 * χ p.2

section tensor
variable {α β : Type*} [Fintype α] [Fintype β]

theorem kronecker_mulVec_tensorVec (A : Matrix α α ℂ) (B : Matrix β β ℂ) (φ : α → ℂ) (χ : β → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec φ χ = tensorVec (A *ᵥ φ) (B *ᵥ χ) := by
  funext p
  change ∑ q : α × β, (A p.1 q.1 * B p.2 q.2) * (φ q.1 * χ q.2) = (∑ a, A p.1 a * φ a) * ∑ b, B p.2 b * χ b
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem braket_tensorVec (φ φ' : α → ℂ) (χ χ' : β → ℂ) : braket (tensorVec φ χ) (tensorVec φ' χ') = braket φ φ' * braket χ χ' := by
  change ∑ q : α × β, star (φ q.1 * χ q.2) * (φ' q.1 * χ' q.2) = (∑ a, star (φ a) * φ' a) * ∑ b, star (χ b) * χ' b
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring

/-- Eigenvectors of `A ⊗ 1 + 1 ⊗ B` from eigenvectors of the factors. -/
theorem kronecker_sum_mulVec [DecidableEq α] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ} {φ : α → ℂ} {χ : β → ℂ} {a b : ℂ}
    (hφ : A *ᵥ φ = a • φ) (hχ : B *ᵥ χ = b • χ) :
    (A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ tensorVec φ χ = (b + a) • tensorVec φ χ := by
  rw [add_mulVec, kronecker_mulVec_tensorVec, kronecker_mulVec_tensorVec, hφ, hχ, one_mulVec, one_mulVec]
  funext p
  simp only [tensorVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end tensor

theorem braket_isometry {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α] {J : Matrix κ α ℂ} (hJ : Jᴴ * J = 1) (φ ψ : α → ℂ) :
    braket (J *ᵥ φ) (J *ᵥ ψ) = braket φ ψ := by
  unfold braket
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ, one_mulVec]

/-- An orthonormal pair of eigenvectors of `K(v,t)` for the central levels `s_min(M)`, `-s_min(M)`, also if they coincide. -/
theorem exists_central_pair {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ∃ φ ψ : SignVec m → ℂ, braket φ φ = 1 ∧ braket ψ ψ = 1 ∧ braket φ ψ = 0 ∧
      opK v t *ᵥ φ = ((sMin (matM v t) : ℝ) : ℂ) • φ ∧ opK v t *ᵥ ψ = ((-sMin (matM v t) : ℝ) : ℂ) • ψ := by
  have hK := opK_isHermitian v t
  obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_eigenvalues_of_le_roots hK (a := sMin (matM v t)) (b := -sMin (matM v t)) (by
    rw [roots_charpoly_opK_central hm, Multiset.map_add]; exact Multiset.le_add_right _ _)
  refine ⟨_, _, (braket_eigenvectorBasis hK i i).trans (by simp), (braket_eigenvectorBasis hK j j).trans (by simp),
    (braket_eigenvectorBasis hK i j).trans (by simp [hij]), ?_, ?_⟩
  · rw [mulVec_eigenvectorBasis_ofReal, hi]
  · rw [mulVec_eigenvectorBasis_ofReal, hj]

/-- Lines 730-736, for free `m`, `v`, `t`, `q`. Premises: the hypothesis of Lemma 2.1, `|d_j| ≤ q t`, with `0 < q < 1/4`, `t > 0`, and the form (2.20)
`H J = J (K(v,t) ⊗ 1 + 1 ⊗ H_rest)` for an isometry `J` (`oneWord_split`). For every unit eigenvector `χ` of `H_rest` with eigenvalue `E`, `H` has
two orthonormal eigenvectors `J (φ_± ⊗ χ)` with eigenvalues `E ± σ`, `0 ≤ σ ≤ t q^D`, also if `σ = 0`. -/
theorem exists_level_pair {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ} {t q : ℝ} (ht : 0 < t)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t)
    {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq β] {H : Matrix κ κ ℂ} {Hr : Matrix β β ℂ}
    {J : Matrix κ (SignVec m × β) ℂ} (hJ : Jᴴ * J = 1)
    (hH : H * J = J * (opK v t ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix (SignVec m) (SignVec m) ℂ) ⊗ₖ Hr))
    {χ : β → ℂ} (hχ : braket χ χ = 1) {E : ℝ} (hE : Hr *ᵥ χ = (E : ℂ) • χ) :
    ∃ (σ : ℝ) (φ ψ : SignVec m → ℂ), 0 ≤ σ ∧ σ ≤ t * q ^ (2 ^ (m - 1)) ∧
      braket (J *ᵥ tensorVec φ χ) (J *ᵥ tensorVec φ χ) = 1 ∧ braket (J *ᵥ tensorVec ψ χ) (J *ᵥ tensorVec ψ χ) = 1 ∧
      braket (J *ᵥ tensorVec φ χ) (J *ᵥ tensorVec ψ χ) = 0 ∧
      H *ᵥ (J *ᵥ tensorVec φ χ) = ((E + σ : ℝ) : ℂ) • (J *ᵥ tensorVec φ χ) ∧
      H *ᵥ (J *ᵥ tensorVec ψ χ) = ((E - σ : ℝ) : ℂ) • (J *ᵥ tensorVec ψ χ) := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ := exists_central_pair hm v t
  refine ⟨_, φ, ψ, sMin_nonneg v t, sMin_le_mul_pow v ht hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [braket_isometry hJ, braket_tensorVec, h1, hχ, one_mul]
  · rw [braket_isometry hJ, braket_tensorVec, h2, hχ, one_mul]
  · rw [braket_isometry hJ, braket_tensorVec, h3, zero_mul]
  · rw [mulVec_mulVec, hH, ← mulVec_mulVec, kronecker_sum_mulVec h4 hE, mulVec_smul, Complex.ofReal_add]
  · rw [mulVec_mulVec, hH, ← mulVec_mulVec, kronecker_sum_mulVec h5 hE, mulVec_smul, sub_eq_add_neg, Complex.ofReal_add]

/-- Lines 734-735: with `q = e^{-2a-4}`, `D ≥ n/2`, `t ≤ 1`: `2 t q^D ≤ 2 e^{-(a+2)n} < e^{-an}`. -/
theorem two_mul_pow_lt_exp {a t : ℝ} (ha : 0 < a) (ht : t ≤ 1) {n D : ℕ} (hn : 1 ≤ n) (hD : n ≤ 2 * D) :
    2 * (t * Real.exp (-2 * a - 4) ^ D) ≤ 2 * Real.exp (-(a + 2) * n) ∧ 2 * Real.exp (-(a + 2) * n) < Real.exp (-a * n) := by
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (mul_le_of_le_one_left (by positivity) ht).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : (n : ℝ) ≤ 2 * D := by exact_mod_cast hD
    nlinarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : -(a + 2) * (n : ℝ) = -a * n + -(2 * n) := by ring
    rw [h2, Real.exp_add]
    have h3 : Real.exp (-(2 * n)) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_strictAnti₀ two_pos ?_
      have := Real.add_one_le_exp (2 * (n : ℝ))
      linarith
    nlinarith [Real.exp_pos (-a * n)]

end SpinCorrelations

end
