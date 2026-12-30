module

public import SpinCorrelations.Lib.Chain.Commute
public import SpinCorrelations.Lib.Chain.Energy
public import SpinCorrelations.Definitions
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Rotations on word subspaces placed in the chain (lines 1015-1024)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The operator `u` on the word subspace at one block, and the identity on its orthogonal complement (line 1019). -/
noncomputable def rotAt (n m a : ℕ) (h : a + wordLen m ≤ n) (u : Matrix (SignVec m) (SignVec m) ℂ) : Op n :=
  1 + wordAt n m a h (u - 1)

section

variable {n m a : ℕ} {h : a + wordLen m ≤ n} (u w : Matrix (SignVec m) (SignVec m) ℂ)

theorem rotAt_sub_one : rotAt n m a h u - 1 = wordAt n m a h (u - 1) := by rw [rotAt, add_sub_cancel_left]

theorem rotAt_mul : rotAt n m a h (u * w) = rotAt n m a h u * rotAt n m a h w := by
  have e : u * w - 1 = (u - 1) + (w - 1) + (u - 1) * (w - 1) := by noncomm_ring
  rw [rotAt, rotAt, rotAt, e, wordAt_add, wordAt_add, wordAt_mul]
  noncomm_ring

theorem rotAt_one : rotAt n m a h 1 = 1 := by rw [rotAt, sub_self, wordAt_zero, add_zero]

theorem conjTranspose_rotAt : (rotAt n m a h u)ᴴ = rotAt n m a h uᴴ := by
  rw [rotAt, rotAt, conjTranspose_add, conjTranspose_one, conjTranspose_wordAt, conjTranspose_sub, conjTranspose_one]

variable {u}

theorem rotAt_mem_unitaryGroup (hu : u ∈ unitaryGroup (SignVec m) ℂ) :
    rotAt n m a h u ∈ unitaryGroup (Config n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_rotAt, ← rotAt_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hu, rotAt_one]

variable (u)

theorem norm_rotAt_sub_one_le : ‖rotAt n m a h u - 1‖ ≤ ‖u - 1‖ := by
  rw [rotAt_sub_one]; exact norm_wordAt_le _

theorem supportedIn_rotAt : SupportedIn (block n a (wordLen m)) (rotAt n m a h u) :=
  SupportedIn.one.add (supportedIn_wordAt _)

/-- A rotation fixes every configuration without a word on its block. -/
theorem rotAt_mulVec_ket {σ : Config n} (hσ : ¬HasWord m a h σ) : rotAt n m a h u *ᵥ ket σ = ket σ := by
  have h0 : wordAt n m a h (u - 1) *ᵥ ket σ = 0 := by
    funext τ
    rw [ket, mulVec_single_one, Matrix.col_apply]
    by_contra hc
    exact hσ (wordAt_ne_zero hc).2.1
  rw [rotAt, add_mulVec, one_mulVec, h0, add_zero]

/-- For distinct intersecting word intervals `(U_I - 1)(U_{I'} - 1) = 0`. -/
theorem rotAt_sub_one_mul_eq_zero {m' a' : ℕ} {h' : a' + wordLen m' ≤ n} (hne : ¬(m = m' ∧ a = a'))
    (hd : ¬Disjoint (block n a (wordLen m)) (block n a' (wordLen m')))
    (u' : Matrix (SignVec m') (SignVec m') ℂ) : (rotAt n m a h u - 1) * (rotAt n m' a' h' u' - 1) = 0 := by
  rw [rotAt_sub_one, rotAt_sub_one]; exact wordAt_mul_eq_zero _ hne hd _

/-- Lines 1023-1024: for `I' ≠ I` the rotation `U_{I'}` commutes with every operator on the word subspace of `I`,
in particular with `V_I` (`A = opV m`) and with `E_I` (`A` diagonal). -/
theorem commute_rotAt_wordAt {m' a' : ℕ} {h' : a' + wordLen m' ≤ n} (hne : ¬(m' = m ∧ a' = a))
    (u' : Matrix (SignVec m') (SignVec m') ℂ) (A : Matrix (SignVec m) (SignVec m) ℂ) :
    Commute (rotAt n m' a' h' u') (wordAt n m a h A) := by
  refine (Commute.one_left _).add_left ?_
  by_cases hd : Disjoint (block n a' (wordLen m')) (block n a (wordLen m))
  · exact (supportedIn_wordAt _).commute hd (supportedIn_wordAt _)
  · rw [commute_iff_eq, wordAt_mul_eq_zero _ hne hd,
      wordAt_mul_eq_zero _ (fun h => hne ⟨h.1.symm, h.2.symm⟩) (fun h => hd h.symm)]

/-- The commutator of `H_cl` with an operator on the word subspace is the commutator with `diag(s·v)`. -/
theorem clOp_mul_wordAt (γ : ℝ) (ω : Disorder n) (A : Matrix (SignVec m) (SignVec m) ℂ) :
    clOp γ ω * wordAt n m a h A = wordAt n m a h A * clOp γ ω +
      wordAt n m a h (diagonal (fun s => (signDot s (effField γ ω m a h) : ℂ)) * A -
        A * diagonal (fun s => (signDot s (effField γ ω m a h) : ℂ))) := by
  ext σ τ
  rw [clOp_eq_diagonal, Matrix.add_apply, diagonal_mul, mul_diagonal]
  by_cases hc : HasWord m a h σ ∧ HasWord m a h τ ∧ ∀ x, x ∉ block n a (wordLen m) → σ x = τ x
  · obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, he⟩ := hc
    rw [wordAt_apply_word he hs hs', wordAt_apply_word he hs hs', Matrix.sub_apply, diagonal_mul, mul_diagonal]
    have := congrArg (fun x : ℝ => (x : ℂ)) (clEnergy_sub γ ω he hs hs')
    push_cast at this
    linear_combination A s s' * this
  · rw [not_ne_iff.1 fun h0 => hc (wordAt_ne_zero (A := A) h0), not_ne_iff.1 fun h0 => hc (wordAt_ne_zero h0)]
    simp

/-- Lines 1016-1019 (first claim): a rotation commutes with `Z_x` for every site `x` that does not carry a variable
spin of its word, so with all exterior fields and bonds, and with the two boundary bonds. -/
theorem commute_rotAt_pauliZ {x : Fin n} (hx : ¬(a + 5 ≤ (x : ℕ) ∧ (x : ℕ) < a + 4 + 4 * m)) :
    Commute (rotAt n m a h u) (pauliZ x) := by
  refine (Commute.one_left _).add_left ?_
  rw [commute_iff_eq]
  ext σ τ
  rw [pauliZ, mul_diagonal, diagonal_mul, mul_comm]
  by_cases h0 : wordAt n m a h (u - 1) σ τ = 0
  · rw [h0]; simp
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, he⟩ := wordAt_ne_zero h0
  have hk : wordLen m = 4 * m + 10 := rfl
  have : σ x = τ x := by
    by_cases hb : x ∈ block n a (wordLen m)
    · rw [mem_block] at hb
      have e : x = ⟨a + (x - a), by omega⟩ := Fin.ext (by simp only; omega)
      have h1 := congrFun hs ⟨x - a, by omega⟩
      have h2 := congrFun hs' ⟨x - a, by omega⟩
      rw [word_eq_letter] at h1 h2
      simp only [window] at h1 h2
      rw [← e] at h1 h2
      rw [h1, h2]
      exact letter_fixed _ _ (by omega)
    · exact he x hb
  rw [this]

variable {u}

/-- Lines 1016-1021: if the unitary `u` diagonalizes `K(v,t)`, `K(v,t) u = u diag μ`, `v` the effective field of the
word interval `I`, then `U_I^† (H_cl + t V_I) U_I = H_cl + E_I` with `E_I = ∑_s (μ_s - s·v) |w(s)⟩⟨w(s)|` on `I`. That `U_I` commutes with
the exterior terms and the boundary bonds is `commute_rotAt_pauliZ`. The diagonalizing `u` is supplied by lines 960-975. -/
theorem rotAt_conj_clOp (hu : u ∈ unitaryGroup (SignVec m) ℂ) (γ : ℝ) (ω : Disorder n) {t : ℝ} {μ : SignVec m → ℝ}
    (hK : opK (effField γ ω m a h) t * u = u * diagonal fun s => (μ s : ℂ)) :
    (rotAt n m a h u)ᴴ * (clOp γ ω + (t : ℂ) • wordVAt n m a h) * rotAt n m a h u =
      clOp γ ω + wordAt n m a h (diagonal fun s => ((μ s - signDot s (effField γ ω m a h) : ℝ) : ℂ)) := by
  set D : Matrix (SignVec m) (SignVec m) ℂ := diagonal fun s => (signDot s (effField γ ω m a h) : ℂ) with hD
  have huu : uᴴ * u = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hu
  have hUU : (rotAt n m a h u)ᴴ * rotAt n m a h u = 1 := by
    rw [conjTranspose_rotAt, ← rotAt_mul, huu, rotAt_one]
  have hmul : ∀ x A, rotAt n m a h x * wordAt n m a h A = wordAt n m a h (x * A) := fun x A => by
    rw [rotAt, Matrix.add_mul, Matrix.one_mul, ← wordAt_mul, ← wordAt_add]
    congr 1; noncomm_ring
  have hmul' : ∀ x A, wordAt n m a h A * rotAt n m a h x = wordAt n m a h (A * x) := fun x A => by
    rw [rotAt, Matrix.mul_add, Matrix.mul_one, ← wordAt_mul, ← wordAt_add]
    congr 1; noncomm_ring
  have h1 : clOp γ ω * rotAt n m a h u = rotAt n m a h u * clOp γ ω + wordAt n m a h (D * u - u * D) := by
    have := clOp_mul_wordAt (h := h) γ ω (u - 1)
    rw [← hD] at this
    rw [rotAt, Matrix.mul_add, this, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, add_assoc]
    congr 3
    noncomm_ring
  have h2 : (clOp γ ω + (t : ℂ) • wordVAt n m a h) * rotAt n m a h u =
      rotAt n m a h u * clOp γ ω + wordAt n m a h (opK (effField γ ω m a h) t * u - u * D) := by
    rw [Matrix.add_mul, h1, wordVAt_eq, Matrix.smul_mul, hmul', ← wordAt_smul, add_assoc, ← wordAt_add]
    congr 2
    rw [opK, ← hD, Matrix.add_mul, Matrix.smul_mul]
    abel
  rw [Matrix.mul_assoc, h2, Matrix.mul_add, ← Matrix.mul_assoc, hUU, Matrix.one_mul, conjTranspose_rotAt, hmul, hK]
  congr 2
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, huu, Matrix.one_mul, Matrix.one_mul, hD, diagonal_sub]
  congr 1
  funext s
  push_cast
  rfl

/-- Lines 1022-1023: `E_I` is diagonal, self-adjoint, supported in `I`, and `‖E_I‖ ≤ c` for every bound `|μ_s - s·v| ≤ c`.
The premise is lines 977-1000, with `c = t_I`; `t_I ≤ γ^{|I|}` is `WordFamily.wordT_le`. -/
theorem wordAt_diagonal_properties {e : SignVec m → ℝ} {c : ℝ} (hc : 0 ≤ c) (he : ∀ s, |e s| ≤ c) :
    (∃ d : Config n → ℝ, wordAt n m a h (diagonal fun s => (e s : ℂ)) = diagonal fun σ => (d σ : ℂ)) ∧
      (wordAt n m a h (diagonal fun s => (e s : ℂ))).IsHermitian ∧
        SupportedIn (block n a (wordLen m)) (wordAt n m a h (diagonal fun s => (e s : ℂ))) ∧
          ‖wordAt n m a h (diagonal fun s => (e s : ℂ))‖ ≤ c := by
  classical
  have h1 : wordAt n m a h (diagonal fun s => (e s : ℂ)) =
      diagonal fun σ => ((if hw : HasWord m a h σ then e hw.choose else 0 : ℝ) : ℂ) := by
    ext σ τ
    by_cases hst : σ = τ
    · subst hst
      rw [diagonal_apply_eq]
      split_ifs with hw
      · rw [wordAt_apply_word (fun _ _ => rfl) hw.choose_spec hw.choose_spec, diagonal_apply_eq]
      · rw [Complex.ofReal_zero]
        by_contra h0
        exact hw (wordAt_ne_zero h0).1
    · rw [diagonal_apply_ne _ hst]
      by_contra h0
      obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩, ho⟩ := wordAt_ne_zero h0
      rw [wordAt_apply_word ho hs hs'] at h0
      have hss : s = s' := by by_contra h'; exact h0 (diagonal_apply_ne _ h')
      subst hss
      refine hst (funext fun x => ?_)
      by_cases hx : x ∈ block n a (wordLen m)
      · rw [mem_block] at hx
        have := congrFun (hs.trans hs'.symm) ⟨x - a, by omega⟩
        simp only [window] at this
        have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at this
      · exact ho x hx
  refine ⟨⟨_, h1⟩, ?_, supportedIn_wordAt _, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_wordAt, diagonal_conjTranspose]
    congr 2
    funext s
    simp
  · refine (norm_wordAt_le _).trans ?_
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
    exact fun s => by simpa using he s

end

namespace WordFamily

variable (F : WordFamily)

theorem wordT_le {n j a : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (ω : Disorder n) (h : a + wordLen (F.size j) ≤ n) :
    0 ≤ F.wordT γ ω j a h ∧ F.wordT γ ω j a h ≤ γ ^ wordLen (F.size j) := by
  have h1 := F.wordWt_pos (wordLen (F.size j))
  have h2 := F.wordWt_le_one (wordLen (F.size j))
  have h3 : 0 ≤ wordAmplitude ω (F.size j) a h := (ω _).2.1
  have h4 : wordAmplitude ω (F.size j) a h ≤ 1 := (ω _).2.2
  have h5 := pow_nonneg hγ (wordLen (F.size j))
  unfold wordT
  refine ⟨by positivity, ?_⟩
  calc _ ≤ γ ^ wordLen (F.size j) * 1 * 1 := by gcongr
    _ = _ := by ring

/-- Lines 1015-1020, for every word family without bridges (`λ = 0`): `H_n = H_cl + ∑_I t_I V_I`, the sum over all
intervals, where the summand is `t_I V_I`, `t_I = γ^{|I|} w_{|I|} ξ_I`, for a word interval and zero otherwise (`place_wordSum`,
`wordTerm_ofStartLen`). For `mainW 0` all weights `w` are one. -/
theorem hamiltonian_eq_of_bridgeWt (hb : ∀ ℓ, F.bridgeWt ℓ = 0) (γ : ℝ) {n : ℕ} (ω : Disorder n) :
    hamiltonian F.toW γ ω = clOp γ ω +
      ∑ I : Interval n, ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.wordSum I.len) := by
  rw [hamiltonian_eq]
  simp [hb]

/-- The summand of a word interval is `t_I V_I`. -/
theorem wordTerm_ofStartLen {j n a : ℕ} (hj : F.j₀ ≤ j) (h : a + wordLen (F.size j) ≤ n) (γ : ℝ) (ω : Disorder n)
    {I : Interval n} (hI : I = Interval.ofStartLen a (wordLen (F.size j)) (by unfold wordLen; omega) h) :
    ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.wordSum I.len) =
      (F.wordT γ ω j a h : ℂ) • wordVAt n (F.size j) a h := by
  subst hI
  rw [place_ofStartLen, Interval.len_ofStartLen, F.wordSum_eq hj rfl, placeAt_wordTerm rfl]
  rfl

end WordFamily

end SpinCorrelations

end
