module

public import SpinCorrelations.Lib.Chain.Cut
public import SpinCorrelations.Lib.Chain.WordSpaces
public import SpinCorrelations.Lib.Chain.WordFamily

/-! # The norm over the joint eigenspaces of the word projections (line 1725); the fast family (lines 1770-1779, 1838-1839) -/

@[expose] public section

namespace SpinCorrelations

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

open Classical in
/-- The projection onto the vectors carried by the configurations with `c σ = b`. -/
noncomputable def blockProj {β : Type*} (c : Config n → β) (b : β) : Op n := diagonal fun σ => if c σ = b then 1 else 0

theorem blockProj_mulVec {β : Type*} (c : Config n → β) (b : β) (ψ : Config n → ℂ) (σ : Config n) [Decidable (c σ = b)] :
    (blockProj c b *ᵥ ψ) σ = if c σ = b then ψ σ else 0 := by
  rw [blockProj, mulVec_diagonal]
  split_ifs <;> simp

theorem norm_sq_toLp (ψ : Config n → ℂ) : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Config n))‖ ^ 2 = ∑ σ, ‖ψ σ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

/-- The norm of an operator that commutes with the projections onto the blocks is at most `C` if it is at most `C` on every block. -/
theorem norm_le_of_blocks {β : Type*} {c : Config n → β} {A : Op n} (hA : ∀ b, Commute (blockProj c b) A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b, ‖A * blockProj c b‖ ≤ C) : ‖A‖ ≤ C := by
  classical
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ψ => ?_
  change ‖(WithLp.toLp 2 (A *ᵥ ψ.ofLp) : EuclideanSpace ℂ (Config n))‖ ≤ C * ‖ψ‖
  refine le_of_sq_le_sq ?_ (by positivity)
  have hψ : ‖ψ‖ ^ 2 = ∑ σ, ‖ψ σ‖ ^ 2 := norm_sq_toLp ψ.ofLp
  rw [mul_pow, hψ, norm_sq_toLp, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image c)
      (g := c) (fun σ _ => Finset.mem_image_of_mem c (Finset.mem_univ σ)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image c)
      (g := c) (fun σ _ => Finset.mem_image_of_mem c (Finset.mem_univ σ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : ∑ σ with c σ = b, ‖(A *ᵥ ψ.ofLp) σ‖ ^ 2 =
      ‖(WithLp.toLp 2 ((A * blockProj c b) *ᵥ (blockProj c b *ᵥ ψ.ofLp)) : EuclideanSpace ℂ (Config n))‖ ^ 2 := by
    have e : (A * blockProj c b) *ᵥ (blockProj c b *ᵥ ψ.ofLp) = blockProj c b *ᵥ (A *ᵥ ψ.ofLp) := by
      have e1 : blockProj c b *ᵥ (blockProj c b *ᵥ ψ.ofLp) = blockProj c b *ᵥ ψ.ofLp := by
        funext σ
        rw [blockProj_mulVec, blockProj_mulVec]
        split_ifs <;> rfl
      rw [← mulVec_mulVec, e1, mulVec_mulVec, ← (hA b).eq, ← mulVec_mulVec]
    rw [norm_sq_toLp, e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [blockProj_mulVec]
    split_ifs <;> simp
  have h2 : ∑ σ with c σ = b, ‖ψ.ofLp σ‖ ^ 2 =
      ‖(WithLp.toLp 2 (blockProj c b *ᵥ ψ.ofLp) : EuclideanSpace ℂ (Config n))‖ ^ 2 := by
    rw [norm_sq_toLp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [blockProj_mulVec]
    split_ifs <;> simp
  rw [h1, h2, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (l2_opNorm_mulVec (A * blockProj c b) (WithLp.toLp 2 (blockProj c b *ᵥ ψ.ofLp))).trans
    (mul_le_mul_of_nonneg_right (h b) (norm_nonneg _))

theorem norm_blockProj_le {β : Type*} (c : Config n → β) (b : β) : ‖blockProj c b‖ ≤ 1 := by
  classical
  rw [blockProj, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro σ
  split_ifs <;> simp

/-- The evolution of a conserved diagonal family: an operator commuting with `E` and `H` evolves inside the blocks of `E`. -/
theorem commute_heisenberg {E H O : Op n} (hE : Commute E H) (hO : Commute E O) (t : ℝ) : Commute E (heisenberg H t O) := by
  have h1 : Commute E (NormedSpace.exp ((Complex.I * t) • H)) := (hE.smul_right _).exp_right
  have h2 : Commute E (NormedSpace.exp ((-(Complex.I * t)) • H)) := (hE.smul_right _).exp_right
  exact (h1.mul_right hO).mul_right h2

/-- Line 1725, for every word family: the joint eigenspaces of all `P_I` (one for each pattern `e` of occurring words) are left
invariant by `τ_t(M_b) - M_b`, its norm is the maximum of the norms on these spaces, and it is at most two. -/
theorem cut_blocks (F : WordFamily) (γ : ℝ) (ω : Disorder n) (t : ℝ) {b : ℕ} (hb : b ≤ n) :
    (∀ e, Commute (blockProj wordPattern' e) (heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b)) ∧
      (∀ C : ℝ, 0 ≤ C → (‖heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b‖ ≤ C ↔
        ∀ e, ‖(heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b) * blockProj wordPattern' e‖ ≤ C)) ∧
      ‖heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by
  classical
  have h1 : ∀ e, Commute (blockProj wordPattern' e) (heisenberg (hamiltonian F.toW γ ω) t (leftZ n b) - leftZ n b) := by
    intro e
    have hM : Commute (blockProj wordPattern' e) (leftZ n b) := by
      rw [leftZ_eq_diagonal hb]; exact commute_diagonal _ _
    have hH : Commute (blockProj wordPattern' e) (hamiltonian F.toW γ ω) := by
      refine commute_diagonal_of_mem (F.hamiltonian_mem_invariant (fun m a h σ τ _ hw => ?_) γ ω)
      have : wordPattern' σ = wordPattern' τ := funext fun p => Bool.eq_iff_iff.2
        (wordPattern'_apply.trans (hw.hasWord_iff.trans wordPattern'_apply.symm))
      rw [this]
    exact (commute_heisenberg hH hM t).sub_right hM
  refine ⟨h1, fun C hC => ⟨fun h e => ?_, norm_le_of_blocks h1 hC⟩, ?_⟩
  · calc _ ≤ _ := l2_opNorm_mul _ _
      _ ≤ C * 1 := mul_le_mul h (norm_blockProj_le _ _) (norm_nonneg _) hC
      _ = C := mul_one C
  · obtain ⟨-, -, -, h⟩ := cut_family F γ ω t hb
    exact h

/-! ### The fast family -/

/-- Lines 1770-1779, 1837-1839: the word sizes `m = j²`, `j ≥ 12`, of the fast family are among the sizes `m ≥ 8` of `W`; so two words of
the fast family on overlapping intervals are equal (nonoverlap), the products of the operators on two different overlapping word intervals vanish,
every `P_I` commutes with `H_n`; and the terms of lengths one and two, which determine the parameters `v_j`, are the same operator for both
families. -/
theorem fast_words (lam γ : ℝ) (ω : Disorder n) :
    (∀ j, 12 ≤ j → 8 ≤ j ^ 2 ∧ (fastFamily lam).size j = j ^ 2) ∧
      (∀ (i j a a' : ℕ) (h : a + wordLen (i ^ 2) ≤ n) (h' : a' + wordLen (j ^ 2) ≤ n) (σ : Config n), 12 ≤ i → 12 ≤ j →
        HasWord (i ^ 2) a h σ → HasWord (j ^ 2) a' h' σ →
          ¬Disjoint (block n a (wordLen (i ^ 2))) (block n a' (wordLen (j ^ 2))) → i = j ∧ a = a') ∧
      (∀ (i j a a' : ℕ) (h : a + wordLen (i ^ 2) ≤ n) (h' : a' + wordLen (j ^ 2) ≤ n), ¬(i = j ∧ a = a') →
          ¬Disjoint (block n a (wordLen (i ^ 2))) (block n a' (wordLen (j ^ 2))) →
          ∀ (A : Matrix (SignVec (i ^ 2)) (SignVec (i ^ 2)) ℂ) (B : Matrix (SignVec (j ^ 2)) (SignVec (j ^ 2)) ℂ),
            wordAt n (i ^ 2) a h A * wordAt n (j ^ 2) a' h' B = 0) ∧
      (∀ (m a : ℕ) (h : a + wordLen m ≤ n), Commute (wordProjAt n m a h) (hamiltonian (fastW lam) γ ω)) ∧
      (∃ T T' : Op n, hamiltonian (mainW lam) γ ω = clOp γ ω + T ∧ hamiltonian (fastW lam) γ ω = clOp γ ω + T' ∧
        T = ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (mainW lam I.len - clW I.len) ∧
        T' = ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (fastW lam I.len - clW I.len)) := by
  refine ⟨fun j hj => ⟨by nlinarith, rfl⟩, fun i j a a' h h' σ _ _ hw hw' hd => ?_, fun i j a a' h h' hne hd A B => ?_,
    fun m a h => ?_, _, _, ?_, ?_, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hw.unique hw' hd
    exact ⟨Nat.pow_left_injective two_ne_zero h1, h2⟩
  · exact wordAt_mul_eq_zero A (fun hc => hne ⟨Nat.pow_left_injective two_ne_zero hc.1, hc.2⟩) hd B
  · rw [fastW_eq]; exact commute_wordProjAt_hamiltonian (fastFamily lam) γ ω
  all_goals
    unfold clOp hamiltonian
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← smul_add, Interval.place, Interval.place, Interval.place, ← placeAt_add, add_sub_cancel]

/-- Lines 1838-1839: the arguments of (5.1) and (5.2) hold for the fast family, and the sum of `k_m 2^{m-k_m}` over `m = j²`,
`j ≥ 12`, is at most the printed one over all `m ≥ 8`. -/
theorem fast_estimates (lam γ : ℝ) (ω : Disorder n) (t : ℝ) :
    (∀ x : Fin n, (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ * (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).re) ∧
      (∑' j : {j : ℕ // 12 ≤ j}, (wordLen ((j : ℕ) ^ 2) : ℝ) * (2 : ℝ) ^ ((((j : ℕ) ^ 2 : ℕ) : ℤ) - (wordLen ((j : ℕ) ^ 2) : ℤ)) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ))) ∧
      ∀ b ≤ n, ‖heisenberg (hamiltonian (fastW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by
  refine ⟨fun x => ?_, ?_, fun b hb => ?_⟩
  · rw [fastW_eq]; exact memory_family (fastFamily lam) γ ω t x
  · let i : {j : ℕ // 12 ≤ j} → {m : ℕ // 8 ≤ m} := fun j => ⟨(j : ℕ) ^ 2, by have := j.2; nlinarith⟩
    have hi : Function.Injective i := fun j j' h =>
      Subtype.ext (Nat.pow_left_injective two_ne_zero (congrArg Subtype.val h))
    have hs := hasSum_memory.1.summable
    exact (hs.comp_injective hi).tsum_le_tsum_of_inj i hi (fun m _ => memory_term_nonneg m) (fun _ => le_rfl) hs
  · rw [fastW_eq]; exact (cut_blocks (fastFamily lam) γ ω t hb).2.2

end SpinCorrelations

end
