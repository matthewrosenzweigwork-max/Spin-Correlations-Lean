module

public import SpinCorrelations.Lib.Matrix.TwoWordEigen
public import SpinCorrelations.Lib.Chain.TwoWord

/-!
# (4.4): the Hamiltonian on two words and a rest in `𝓕_T` (lines 1317-1329)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

theorem opK_isHermitian' {m : ℕ} (v : Fin m → ℝ) (t : ℝ) : (opK v t).IsHermitian :=
  ((IsRealSymm.diagonal _).add (.smul _ (opV_isRealSymm _))).isHermitian

theorem opG_isHermitian {m : ℕ} (vL : Fin m → ℝ) (tL : ℝ) (vR : Fin m → ℝ) (tR u : ℝ) :
    (opG vL tL vR tR u).IsHermitian := by
  have h1 : (ketbra (omegaSign m) (omegaSign m)).IsHermitian := by
    ext p q
    simp [ketbra, vecMulVec_apply, conjTranspose_apply, mul_comm]
  unfold Matrix.IsHermitian opG
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    (opK_isHermitian' vL tL).eq, (opK_isHermitian' vR tR).eq, conjTranspose_smul, h1.eq]
  simp

namespace WordFamily

variable (F : WordFamily)

/-- Lines 1323-1329, for every word family: let `I_L`, `I_R` be the word intervals with `a` and `a + r` sites to
their left, `r` a bridge distance of the index `j`, both in the chain. On `𝓚_m ⊗ 𝓚_m ⊗ 𝓕_T`
`H_n = G ⊗ 1 + 1 ⊗ H_rest`, `G = K(v_L,t_L) ⊗ 1 + 1 ⊗ K(v_R,t_R) + u |Ω_m⟩⟨Ω_m|`, `u = bridgeU` (`= λ γ^{k+r} ξ_F` for
`W(λ)`), `F` the hull of the two intervals; the scalars `c_I` and the boundary fields of both words are in `H_rest`. `H_rest` is
Hermitian and preserves the magnetization of the remaining spins. -/
theorem twoWord_split {j : ℕ} (hj : F.j₀ ≤ j) {n a r : ℕ} (hr : r ∈ F.dist j)
    (hF : a + (wordLen (F.size j) + r) ≤ n) (γ : ℝ) (ω : Disorder n) :
    ∃ Hr : Matrix (F.FreeRest n j a (a + r)) (F.FreeRest n j a (a + r)) ℂ,
      Hr.IsHermitian ∧ (∀ ρ ρ', restMag ρ.1 ≠ restMag ρ'.1 → Hr ρ ρ' = 0) ∧
        hamiltonian F.toW γ ω * inj (F.glueFree n j a (a + r)) = inj (F.glueFree n j a (a + r)) *
          (opG (effField γ ω (F.size j) a (by omega)) (F.wordT γ ω j a (by omega))
            (effField γ ω (F.size j) (a + r) (by omega)) (F.wordT γ ω j (a + r) (by omega))
            (F.bridgeU γ ω j a r hF) ⊗ₖ 1 + 1 ⊗ₖ Hr) := by
  set k := wordLen (F.size j) with hk
  have hk0 : 0 < k := by rw [hk]; unfold wordLen; omega
  have hr3 : 3 * k ≤ r := F.dist_ge hj hr
  have ha : a + k ≤ n := by omega
  have hb : a + r + k ≤ n := by omega
  have hab : Disjoint (block n a (wordLen (F.size j))) (block n (a + r) (wordLen (F.size j))) :=
    block_disjoint_of_le (by omega)
  set IL := Interval.ofStartLen a k hk0 ha with hIL
  set IR := Interval.ofStartLen (a + r) k hk0 hb with hIR
  set IF := Interval.ofStartLen a (k + r) (by omega) hF with hIF
  have hLR : IL ≠ IR := fun h => by
    have := congrArg (fun I : Interval n => (I.first : ℕ)) h
    simp only [hIL, hIR, Interval.ofStartLen] at this
    omega
  have hL : IL.len = k := Interval.len_ofStartLen hk0 ha
  have hR' : IR.len = k := Interval.len_ofStartLen hk0 hb
  have hF' : IF.len = k + r := Interval.len_ofStartLen (by omega) hF
  -- all terms that act on the rest only
  have hR : (∑ I ∈ (Finset.univ.erase IL).erase IR, ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) •
        I.place (F.wordSum I.len)) +
      (∑ I ∈ Finset.univ.erase IF, ((γ ^ I.len * F.bridgeWt I.len * amplitude ω I : ℝ) : ℂ) •
        I.place (F.bridgeSum I.len)) ∈ restSubmodule (F.glueFree n j a (a + r)) := by
    refine add_mem (sum_mem fun I hI => Submodule.smul_mem _ _ ?_) (sum_mem fun I hI => Submodule.smul_mem _ _ ?_)
    · have h1 := Finset.ne_of_mem_erase hI
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hI)
      rcases F.place_wordSum I with h0 | ⟨i, hi, hl, he⟩
      · rw [h0]; exact zero_mem _
      · rw [he]
        refine F.wordAt_mem_restFree ha hb hab _ (fun hc => ?_) _
        have hl' : I.len = k := by rw [hl, hc.1]
        have hI' := Interval.eq_ofStartLen hk0 hl'
        rcases hc.2 with h3 | h3
        · exact h2 (by rw [hI']; simp only [h3, hIL])
        · exact h1 (by rw [hI']; simp only [h3, hIR])
    · have h1 := Finset.ne_of_mem_erase hI
      rcases F.place_bridgeSum I with h0 | ⟨i, s, hi, hs, hl, he⟩
      · rw [h0]; exact zero_mem _
      · rw [he]
        refine F.bridgeAt_mem_restFree hj ha hb hab hi hs _ _ ?_ ?_
        · rintro ⟨rfl, h2, h3⟩
          have hs' : s = r := by omega
          have hI' := Interval.eq_ofStartLen (ℓ := k + r) (by omega) (hs' ▸ hl)
          exact h1 (by rw [hI']; simp only [h2, hIF])
        · rintro ⟨-, h2, h3⟩
          omega
  obtain ⟨B, hB⟩ := hR
  obtain ⟨e, he⟩ := F.clOp_mul_inj_glueFree ha hb hab γ ω
  have hWL : ((γ ^ IL.len * F.wordWt IL.len * amplitude ω IL : ℝ) : ℂ) • IL.place (F.wordSum IL.len) =
      (F.wordT γ ω j a ha : ℂ) • wordAt n (F.size j) a ha (opV (F.size j)) := by
    rw [place_ofStartLen, hL, F.wordSum_eq hj rfl, placeAt_wordTerm rfl]
    rfl
  have hWR : ((γ ^ IR.len * F.wordWt IR.len * amplitude ω IR : ℝ) : ℂ) • IR.place (F.wordSum IR.len) =
      (F.wordT γ ω j (a + r) hb : ℂ) • wordAt n (F.size j) (a + r) hb (opV (F.size j)) := by
    rw [place_ofStartLen, hR', F.wordSum_eq hj rfl, placeAt_wordTerm rfl]
    rfl
  have hWF : ((γ ^ IF.len * F.bridgeWt IF.len * amplitude ω IF : ℝ) : ℂ) • IF.place (F.bridgeSum IF.len) =
      (F.bridgeU γ ω j a r hF : ℂ) • bridgeAt n (F.size j) a (a + r) ha hb := by
    rw [place_ofStartLen, hF', F.bridgeSum_eq hj hr rfl, placeAt_bridgeTerm hr rfl]
    rfl
  have key : hamiltonian F.toW γ ω * inj (F.glueFree n j a (a + r)) = inj (F.glueFree n j a (a + r)) *
      (opG (effField γ ω (F.size j) a ha) (F.wordT γ ω j a ha) (effField γ ω (F.size j) (a + r) hb)
        (F.wordT γ ω j (a + r) hb) (F.bridgeU γ ω j a r hF) ⊗ₖ 1 + 1 ⊗ₖ (diagonal e + B)) := by
    have hsplit : hamiltonian F.toW γ ω = clOp γ ω +
        (F.wordT γ ω j a ha : ℂ) • wordAt n (F.size j) a ha (opV (F.size j)) +
        (F.wordT γ ω j (a + r) hb : ℂ) • wordAt n (F.size j) (a + r) hb (opV (F.size j)) +
        (F.bridgeU γ ω j a r hF : ℂ) • bridgeAt n (F.size j) a (a + r) ha hb +
        ((∑ I ∈ (Finset.univ.erase IL).erase IR, ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) •
          I.place (F.wordSum I.len)) +
        (∑ I ∈ Finset.univ.erase IF, ((γ ^ I.len * F.bridgeWt I.len * amplitude ω I : ℝ) : ℂ) •
          I.place (F.bridgeSum I.len))) := by
      rw [hamiltonian_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ IL),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hLR.symm, Finset.mem_univ IR⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ IF), hWL, hWR, hWF]
      abel
    rw [hsplit]
    simp only [Matrix.add_mul, Matrix.smul_mul] at hB ⊢
    rw [hB, he, F.wordAt_left_mul_inj ha hb hab, F.wordAt_right_mul_inj ha hb hab, F.bridgeAt_mul_inj ha hb hab]
    simp only [← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    simp only [opG, opK, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul]
    abel
  obtain ⟨h1, h2⟩ := isHermitian_rest (F.glueFree_injective ha hb hab) (F.hamiltonian_isRealSymm γ ω).isHermitian
    (opG_isHermitian _ _ _ _ _) key
  refine ⟨_, h1, fun ρ ρ' hρ => ?_, key⟩
  rw [h2 (fun _ => true, fun _ => true) ρ ρ' fun hc => hρ (by rw [hc])]
  by_contra h0
  have := preservesMagnetization_iff.1 (F.hamiltonian_preservesMagnetization γ ω) _ _ h0
  rw [glueFree, glueFree, magnetization_glueTwo ha hb hab, magnetization_glueTwo ha hb hab] at this
  exact hρ this

end WordFamily

end SpinCorrelations

end
