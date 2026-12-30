module

public import SpinCorrelations.Lib.Matrix.VecNorm
public import SpinCorrelations.Lib.Prob.AffineUniform
public import SpinCorrelations.Definitions
public import Mathlib.Data.Fin.Tuple.Sort

/-! Noninteracting spins: superpositions of two product states, and the pigeonhole bound for the spacing (lines 104-120). -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

theorem hamiltonian_freeW (γ : ℝ) (ω : Disorder n) : hamiltonian freeW γ ω = diagonal fun σ => (freeEnergy ω σ : ℂ) := by
  have h1 : ∀ I : Interval n, I.place (freeW I.len) = 0 := fun I => by
    ext σ τ; simp [Interval.place, placeAt, freeW]
  unfold hamiltonian
  have h2 : ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (freeW I.len) = 0 :=
    Finset.sum_eq_zero fun I _ => by rw [h1 I, smul_zero]
  rw [h2, add_zero]
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases h : σ = τ
  · subst h; simp [pauliZ, freeEnergy]
  · simp [pauliZ, h]

theorem superposition_eq (σ τ : Config n) (b : Bool) :
    superposition σ τ b = ((√2 : ℝ) : ℂ)⁻¹ • (ket σ + ((spin b : ℤ) : ℂ) • ket τ) := rfl

theorem spin_mul_self (b : Bool) : ((spin b : ℤ) : ℂ) * ((spin b : ℤ) : ℂ) = 1 := by cases b <;> simp [spin]

theorem star_spin (b : Bool) : star ((spin b : ℤ) : ℂ) = ((spin b : ℤ) : ℂ) := by simp

theorem sqrt_two_inv_sq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The mean of a diagonal observable in either superposition is the mean of its two values. -/
theorem braket_superposition {σ τ : Config n} (hne : σ ≠ τ) (b : Bool) (d : Config n → ℂ) :
    braket (superposition σ τ b) (diagonal d *ᵥ superposition σ τ b) = (d σ + d τ) / 2 := by
  have h1 : diagonal d *ᵥ superposition σ τ b = ((√2 : ℝ) : ℂ)⁻¹ • (d σ • ket σ + (((spin b : ℤ) : ℂ) * d τ) • ket τ) := by
    rw [superposition_eq, mulVec_smul, mulVec_add, mulVec_smul, diagonal_mulVec_ket, diagonal_mulVec_ket, smul_smul]
  have h2 : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [h1, superposition_eq, braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_add_right, braket_smul_left, braket_smul_left]
  simp only [braket_smul_right, braket_ket, hne, hne.symm, ite_true, ite_false, h2, star_spin]
  linear_combination (d σ + ((spin b : ℤ) : ℂ) * ((spin b : ℤ) : ℂ) * d τ) * sqrt_two_inv_sq + (2 : ℂ)⁻¹ * d τ * spin_mul_self b

theorem spin_add_of_ne {a b : Bool} (h : a ≠ b) : ((spin a : ℤ) : ℂ) + ((spin b : ℤ) : ℂ) = 0 := by
  cases a <;> cases b <;> simp_all [spin]

theorem spin_mul_eq_of_ne {a b c d : Bool} (h : a ≠ b) (h' : c ≠ d) : spin a * spin c = spin b * spin d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [spin]

/-- Lines 104-109: in `(|σ⟩ ± |τ⟩)/√2`, where `σ`, `τ` differ at `x` and `y`, the means of `Z_x`, `Z_y` are
`(σ_x + τ_x)/2 = (σ_y + τ_y)/2 = 0`, and `σ_xσ_y = τ_xτ_y`, so `Z_xZ_y` is constant. -/
theorem superposition_means {σ τ : Config n} {x y : Fin n} (hx : σ x ≠ τ x) (hy : σ y ≠ τ y) (b : Bool) :
    braket (superposition σ τ b) (superposition σ τ b) = 1 ∧
      (braket (superposition σ τ b) (pauliZ x *ᵥ superposition σ τ b) = (((spin (σ x) : ℤ) : ℂ) + ((spin (τ x) : ℤ) : ℂ)) / 2 ∧
        (((spin (σ x) : ℤ) : ℂ) + ((spin (τ x) : ℤ) : ℂ)) / 2 = 0) ∧
      (braket (superposition σ τ b) (pauliZ y *ᵥ superposition σ τ b) = (((spin (σ y) : ℤ) : ℂ) + ((spin (τ y) : ℤ) : ℂ)) / 2 ∧
        (((spin (σ y) : ℤ) : ℂ) + ((spin (τ y) : ℤ) : ℂ)) / 2 = 0) ∧
      spin (σ x) * spin (σ y) = spin (τ x) * spin (τ y) ∧
      (pauliZ x * pauliZ y) *ᵥ superposition σ τ b = ((spin (σ x) * spin (σ y) : ℤ) : ℂ) • superposition σ τ b := by
  have hne : σ ≠ τ := fun h => hx (by rw [h])
  have h1 := spin_mul_eq_of_ne hx hy
  refine ⟨?_, ⟨braket_superposition hne b _, by rw [spin_add_of_ne hx, zero_div]⟩, ⟨braket_superposition hne b _, by rw [spin_add_of_ne hy, zero_div]⟩, h1, ?_⟩
  · have h2 := braket_superposition hne b fun _ => 1
    rw [diagonal_one, one_mulVec] at h2
    rw [h2]; norm_num
  · have h3 : ((spin (σ x) : ℤ) : ℂ) * ((spin (σ y) : ℤ) : ℂ) = ((spin (τ x) : ℤ) : ℂ) * ((spin (τ y) : ℤ) : ℂ) := by exact_mod_cast h1
    rw [pauliZ, pauliZ, diagonal_mul_diagonal, superposition_eq, mulVec_smul, mulVec_add, mulVec_smul, diagonal_mulVec_ket, diagonal_mulVec_ket, ← h3,
      Int.cast_mul]
    module

/-- Lines 109-110: `Cov(Z_x,Z_y) = σ_xσ_y = ±1` in either superposition. -/
theorem cov_superposition {σ τ : Config n} {x y : Fin n} (hx : σ x ≠ τ x) (hy : σ y ≠ τ y) (b : Bool) :
    cov (superposition σ τ b) (pauliZ x) (pauliZ y) = ((spin (σ x) * spin (σ y) : ℤ) : ℂ) ∧ ‖cov (superposition σ τ b) (pauliZ x) (pauliZ y)‖ = 1 := by
  obtain ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, -, h4⟩ := superposition_means hx hy b
  have h5 : cov (superposition σ τ b) (pauliZ x) (pauliZ y) = ((spin (σ x) * spin (σ y) : ℤ) : ℂ) := by
    unfold cov
    rw [h4, braket_smul_right, h1, h2, h2', zero_mul, sub_zero, mul_one]
  refine ⟨h5, ?_⟩
  rw [h5]
  cases σ x <;> cases σ y <;> simp [spin]

/-! ### The perturbation -/

section perturbation
variable (σ τ : Config n)

/-- The Pauli matrix `X` on the span of `|σ⟩`, `|τ⟩`. -/
def swapX : Op n := ketbra (ket σ) (ket τ) + ketbra (ket τ) (ket σ)

/-- The Pauli matrix `Z` on the span of `|σ⟩`, `|τ⟩`. -/
def swapZ : Op n := ketbra (ket σ) (ket σ) - ketbra (ket τ) (ket τ)

variable {σ τ}

theorem swapX_sub_swapZ_isHermitian : (swapX σ τ - swapZ σ τ).IsHermitian := by
  rw [IsHermitian, swapX, swapZ]
  simp only [conjTranspose_sub, conjTranspose_add, ketbra_conjTranspose]
  rw [add_comm]

/-- `‖X - Z‖ = √2`, as `(X - Z)² = 2(|σ⟩⟨σ| + |τ⟩⟨τ|)`. -/
theorem norm_swapX_sub_swapZ (hne : σ ≠ τ) : ‖swapX σ τ - swapZ σ τ‖ = √2 := by
  have h1 : (swapX σ τ - swapZ σ τ)ᴴ * (swapX σ τ - swapZ σ τ) = diagonal fun ρ => if ρ = σ ∨ ρ = τ then (2 : ℂ) else 0 := by
    have h2 : (swapX σ τ - swapZ σ τ)ᴴ * (swapX σ τ - swapZ σ τ) = (2 : ℂ) • (ketbra (ket σ) (ket σ) + ketbra (ket τ) (ket τ)) := by
      rw [swapX_sub_swapZ_isHermitian.eq, swapX, swapZ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, ketbra_mul_ketbra, braket_ket, hne, hne.symm, ite_true, ite_false,
        one_smul, zero_smul]
      module
    rw [h2]
    ext a b
    have e : ∀ ρ : Config n, ketbra (ket ρ) (ket ρ) a b = if a = ρ ∧ b = ρ then 1 else 0 := fun ρ => by
      simp only [ketbra, vecMulVec_apply, ket, Pi.star_apply, Pi.single_apply]; split_ifs <;> simp_all
    rw [Matrix.smul_apply, Matrix.add_apply, e, e, diagonal_apply]
    by_cases h3 : a = b
    · subst h3
      by_cases h4 : a = σ <;> by_cases h5 : a = τ <;> simp_all
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 (h.1.trans h.2.symm), ite_eq_right fun h => h3 (h.1.trans h.2.symm)]; simp
  have h2 := l2_opNorm_conjTranspose_mul_self (swapX σ τ - swapZ σ τ)
  have h3 : ‖(diagonal fun ρ => if ρ = σ ∨ ρ = τ then (2 : ℂ) else 0 : Op n)‖ = 2 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_two).2 fun ρ => ?_) ?_
    · split_ifs <;> simp
    · have := norm_le_pi_norm (fun ρ : Config n => if ρ = σ ∨ ρ = τ then (2 : ℂ) else 0) σ
      simpa using this
  rw [h1, h3] at h2
  exact ((Real.sqrt_eq_iff_mul_self_eq zero_le_two (norm_nonneg _)).2 h2).symm

/-- Lines 110-113: `H' = H + ((E-E')/2)(X - Z)`, with `X`, `Z` the Pauli matrices on the span of `|σ⟩`, `|τ⟩`, has the eigenvectors `(|σ⟩ ± |τ⟩)/√2` for
the old eigenvalues `E`, `E'`, keeps all other eigenvectors, and `‖H' - H‖ = |E - E'|/√2 ≤ |E - E'|`. -/
theorem superposition_hamiltonian (γ : ℝ) (ω : Disorder n) (hne : σ ≠ τ) :
    let H' := hamiltonian freeW γ ω + (((freeEnergy ω σ - freeEnergy ω τ) / 2 : ℝ) : ℂ) • (swapX σ τ - swapZ σ τ)
    H'.IsHermitian ∧ H' *ᵥ superposition σ τ true = (freeEnergy ω σ : ℂ) • superposition σ τ true ∧
      H' *ᵥ superposition σ τ false = (freeEnergy ω τ : ℂ) • superposition σ τ false ∧
      (∀ ρ, ρ ≠ σ → ρ ≠ τ → H' *ᵥ ket ρ = (freeEnergy ω ρ : ℂ) • ket ρ) ∧
      ‖H' - hamiltonian freeW γ ω‖ = |freeEnergy ω σ - freeEnergy ω τ| / √2 ∧
      |freeEnergy ω σ - freeEnergy ω τ| / √2 ≤ |freeEnergy ω σ - freeEnergy ω τ| := by
  intro H'
  have hact : ∀ ρ : Config n, H' *ᵥ ket ρ = (freeEnergy ω ρ : ℂ) • ket ρ + (((freeEnergy ω σ - freeEnergy ω τ) / 2 : ℝ) : ℂ) •
      ((if τ = ρ then (1 : ℂ) else 0) • ket σ + (if σ = ρ then (1 : ℂ) else 0) • ket τ -
        ((if σ = ρ then (1 : ℂ) else 0) • ket σ - (if τ = ρ then (1 : ℂ) else 0) • ket τ)) := fun ρ => by
    simp only [H', hamiltonian_freeW, add_mulVec, smul_mulVec, sub_mulVec, swapX, swapZ, ketbra_mulVec, braket_ket, diagonal_mulVec_ket]
  have hσ := hact σ
  have hτ := hact τ
  simp only [hne, hne.symm, ite_true, ite_false, one_smul, zero_smul] at hσ hτ
  refine ⟨?_, ?_, ?_, fun ρ h1 h2 => ?_, ?_, div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 one_le_two)⟩
  · refine IsHermitian.add ?_ ?_
    · rw [hamiltonian_freeW]
      exact isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal _)
    · rw [IsHermitian, conjTranspose_smul, swapX_sub_swapZ_isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [superposition_eq, mulVec_smul, mulVec_add, mulVec_smul, hσ, hτ, show spin true = 1 from rfl]
    push_cast
    module
  · rw [superposition_eq, mulVec_smul, mulVec_add, mulVec_smul, hσ, hτ, show spin false = -1 from rfl]
    push_cast
    module
  · rw [hact, ite_eq_right h1.symm, ite_eq_right h2.symm]; simp
  · simp only [H', add_sub_cancel_left]
    rw [norm_smul, norm_swapX_sub_swapZ hne, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have h3 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    rw [div_mul_eq_mul_div, div_eq_div_iff two_ne_zero (Real.sqrt_ne_zero'.2 two_pos), mul_assoc, h3]

end perturbation

/-! ### The minimum spacing -/

theorem freeEnergy_mem (ω : Disorder n) (σ : Config n) : |freeEnergy ω σ| ≤ n := by
  unfold freeEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans (by simp))
  have h1 : 0 ≤ field ω x ∧ field ω x ≤ 1 := (ω (Sum.inl x)).2
  have h2 : |((spin (σ x) : ℤ) : ℝ)| = 1 := by cases σ x <;> simp [spin]
  rw [abs_mul, h2, mul_one, abs_of_nonneg h1.1]
  exact h1.2

/-- Lines 117-118: the `2^n` eigenvalues of the free Hamiltonian are the sums `∑ h_xσ_x`, which lie in `[-n,n]` since `0 ≤ h_x ≤ 1`. -/
theorem roots_charpoly_freeW (γ : ℝ) (ω : Disorder n) :
    (hamiltonian freeW γ ω).charpoly.roots = Finset.univ.val.map (fun σ => (freeEnergy ω σ : ℂ)) ∧
      (hamiltonian freeW γ ω).charpoly.roots.card = 2 ^ n ∧ ∀ σ : Config n, |freeEnergy ω σ| ≤ n := by
  have h1 := roots_charpoly_diagonal fun σ : Config n => (freeEnergy ω σ : ℂ)
  rw [← hamiltonian_freeW γ ω] at h1
  refine ⟨h1, ?_, freeEnergy_mem ω⟩
  rw [h1, Multiset.card_map, Finset.card_val, Finset.card_univ]
  simp [Config]

/-- Of `N ≥ 2` real numbers in an interval of length `L` two are within `L/(N-1)`. -/
theorem exists_close_pair {ι : Type*} [Fintype ι] {f : ι → ℝ} {a b : ℝ} (h : ∀ i, a ≤ f i ∧ f i ≤ b) {N : ℕ} (hN : Fintype.card ι = N + 2) :
    ∃ i j, i ≠ j ∧ |f i - f j| ≤ (b - a) / (N + 1) := by
  let e : Fin (N + 2) ≃ ι := (Fintype.equivFinOfCardEq hN).symm
  let s := Tuple.sort (f ∘ e)
  let g : Fin (N + 2) → ℝ := (f ∘ e) ∘ s
  have hg : Monotone g := Tuple.monotone_sort (f ∘ e)
  by_contra hne
  push Not at hne
  -- consecutive ordered points are farther apart than `(b-a)/(N+1)`
  have h1 : ∀ k : ℕ, ∀ hk : k < N + 2, g 0 + k * ((b - a) / (N + 1)) ≤ g ⟨k, hk⟩ ∧ (0 < k → g 0 + k * ((b - a) / (N + 1)) < g ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => exact fun hk => ⟨by simp, fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      intro hk
      have h2 := (ih (by omega)).1
      have h3 := hne (e (s ⟨k + 1, hk⟩)) (e (s ⟨k, by omega⟩)) fun h => by
        have := congrArg Fin.val (s.injective (e.injective h)); simp at this
      have h4 : g ⟨k, by omega⟩ ≤ g ⟨k + 1, hk⟩ := hg (Fin.mk_le_mk.2 (Nat.le_succ k))
      have h5 : (b - a) / (N + 1) < g ⟨k + 1, hk⟩ - g ⟨k, by omega⟩ := by rwa [← abs_of_nonneg (sub_nonneg.2 h4)]
      have h6 : g 0 + ((k + 1 : ℕ) : ℝ) * ((b - a) / (N + 1)) < g ⟨k + 1, hk⟩ := by push_cast; linarith
      exact ⟨h6.le, fun _ => h6⟩
  have h2 := (h1 (N + 1) (by omega)).2 (Nat.succ_pos N)
  have h3 : ((N + 1 : ℕ) : ℝ) * ((b - a) / (N + 1)) = b - a := by push_cast; field_simp
  rw [h3] at h2
  have h4 := (h (e (s 0))).1
  have h5 := (h (e (s ⟨N + 1, by omega⟩))).2
  have h6 : g 0 = f (e (s 0)) := rfl
  have h7 : g ⟨N + 1, by omega⟩ = f (e (s ⟨N + 1, by omega⟩)) := rfl
  linarith

/-- Lines 118-119: two of the `2^n` levels in `[-n,n]` are within `2n/(2^n-1)`. -/
theorem gap_freeW_le (γ : ℝ) (hn : 1 ≤ n) (ω : Disorder n) : gap (hamiltonian freeW γ ω) ≤ 2 * n / (2 ^ n - 1) := by
  have h1 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) two_pos hn
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' h1
  have hc : Fintype.card (Config n) = N + 2 := by rw [← hN]; simp [Config]
  obtain ⟨σ, τ, hne, h⟩ := exists_close_pair (f := fun σ => freeEnergy ω σ) (a := -n) (b := n) (fun σ => abs_le.1 (freeEnergy_mem ω σ)) hc
  have h2 : ((2 : ℝ) ^ n - 1) = N + 1 := by
    have h3 : ((2 ^ n : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by rw [hN]
    push_cast at h3; linarith
  rw [hamiltonian_freeW, h2]
  refine (gap_diagonal_le _ hne).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans (le_of_eq (by ring))

end SpinCorrelations

end
