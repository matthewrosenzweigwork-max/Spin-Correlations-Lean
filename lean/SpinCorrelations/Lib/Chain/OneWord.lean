module

public import SpinCorrelations.Lib.Chain.Split
public import SpinCorrelations.Lib.Chain.Energy
public import SpinCorrelations.Lib.Chain.RealSymm

/-!
# One word and the rest of the chain (lines 719-730)
-/

@[expose] public section

namespace SpinCorrelations

open Matrix Kronecker

section Glue

variable {n m a : ℕ}

theorem window_wordPattern (h : a + wordLen m ≤ n) (s : SignVec m) : window a h (wordPattern n a s) = word s := by
  funext i
  have := i.2
  simp only [window, wordPattern]
  rw [dite_eq_left (by omega)]
  congr 1
  apply Fin.ext
  simp

theorem glueWord_of_notMem (p : SignVec m × RestConfig (block n a (wordLen m))) {x : Fin n}
    (hx : x ∉ block n a (wordLen m)) : glueWord n m a p x = p.2 ⟨x, hx⟩ := by
  rw [glueWord, glue, dite_eq_right hx]

theorem window_glueWord (h : a + wordLen m ≤ n) (p : SignVec m × RestConfig (block n a (wordLen m))) :
    window a h (glueWord n m a p) = word p.1 := by
  rw [← window_wordPattern h p.1]
  refine window_congr h fun x hx => ?_
  rw [glueWord, glue, dite_eq_left hx]

theorem hasWord_glueWord (h : a + wordLen m ≤ n) (p : SignVec m × RestConfig (block n a (wordLen m))) :
    HasWord m a h (glueWord n m a p) := ⟨p.1, window_glueWord h p⟩

theorem eq_of_window (h : a + wordLen m ≤ n) {σ τ : Config n} (hw : window a h σ = window a h τ) {x : Fin n}
    (hx : x ∈ block n a (wordLen m)) : σ x = τ x := by
  rw [mem_block] at hx
  have := congrFun hw ⟨x - a, by omega⟩
  simp only [window] at this
  have e : (⟨a + (x - a), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
  rwa [e] at this

theorem eq_glueWord (h : a + wordLen m ≤ n) {σ : Config n} {p : SignVec m × RestConfig (block n a (wordLen m))}
    (hs : window a h σ = word p.1) (hr : ∀ x (hx : x ∉ block n a (wordLen m)), σ x = p.2 ⟨x, hx⟩) :
    σ = glueWord n m a p := by
  funext x
  by_cases hx : x ∈ block n a (wordLen m)
  · exact eq_of_window h (hs.trans (window_glueWord h p).symm) hx
  · rw [glueWord_of_notMem p hx, hr x hx]

theorem glueWord_injective (h : a + wordLen m ≤ n) : Function.Injective (glueWord n m a) := by
  intro p q hpq
  refine Prod.ext (word_injective ?_) (funext fun x => ?_)
  · rw [← window_glueWord h, ← window_glueWord h, hpq]
  · rw [← glueWord_of_notMem p x.2, ← glueWord_of_notMem q x.2, hpq]

/-- A word is neutral, so the magnetization of `|w_m(s)⟩ ⊗ |ρ⟩` is that of `ρ`. -/
theorem magnetization_glueWord (h : a + wordLen m ≤ n) (p : SignVec m × RestConfig (block n a (wordLen m))) :
    magnetization (glueWord n m a p) = restMag p.2 := by
  rw [magnetization_eq_of_hasWord (hasWord_glueWord h p), restMag]
  rw [← Finset.sum_subtype_of_mem (p := fun x => x ∉ block n a (wordLen m))
    (f := fun x => spin (glueWord n m a p x)) (s := (block n a (wordLen m))ᶜ) (fun x hx => Finset.mem_compl.1 hx)]
  refine Finset.sum_congr (Finset.eq_univ_of_forall fun x => ?_) fun x _ => ?_
  · rw [Finset.mem_subtype, Finset.mem_compl]; exact x.2
  · rw [glueWord_of_notMem p x.2]

/-- An operator supported off the word block acts on the rest only. -/
theorem mem_rest_of_supportedIn (h : a + wordLen m ≤ n) {S : Finset (Fin n)}
    (hS : Disjoint S (block n a (wordLen m))) {A : Op n} (hA : SupportedIn S A) :
    A ∈ restSubmodule (glueWord n m a) := by
  have hS' : ∀ x ∈ block n a (wordLen m), x ∉ S := fun x hx hx' => Finset.disjoint_left.1 hS hx' hx
  refine mem_restSubmodule_of (glueWord_injective h) (fun σ s ρ h0 => ?_) fun s s' ρ ρ' => ?_
  · have h1 : ∀ x ∉ S, σ x = glueWord n m a (s, ρ) x := fun x hx => by
      by_contra hc; exact h0 (hA.apply_eq_zero hx hc)
    refine ⟨fun x => σ x, eq_glueWord h ?_ fun x hx => rfl⟩
    rw [window_congr h fun x hx => h1 x (hS' x hx), window_glueWord]
  · by_cases hρ : ∀ x : {x : Fin n // x ∉ block n a (wordLen m)}, (x : Fin n) ∉ S → ρ' x = ρ x
    · refine hA.apply_congr (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases hb : x ∈ block n a (wordLen m)
        · exact eq_of_window h (by rw [window_glueWord, window_glueWord]) hb
        · rw [glueWord_of_notMem _ hb, glueWord_of_notMem _ hb]; exact hρ ⟨x, hb⟩ hx
      · by_cases hb : x ∈ block n a (wordLen m)
        · exact eq_of_window h (by rw [window_glueWord, window_glueWord]) hb
        · rw [glueWord_of_notMem _ hb, glueWord_of_notMem _ hb]; exact hρ ⟨x, hb⟩ hx
      · have hb := Finset.disjoint_left.1 hS hx
        rw [glueWord_of_notMem _ hb, glueWord_of_notMem _ hb]
      · have hb := Finset.disjoint_left.1 hS hx
        rw [glueWord_of_notMem _ hb, glueWord_of_notMem _ hb]
    · push Not at hρ
      obtain ⟨x, hx, hne⟩ := hρ
      rw [hA.apply_eq_zero hx, hA.apply_eq_zero hx]
      · rw [glueWord_of_notMem _ x.2, glueWord_of_notMem _ x.2]; exact hne
      · rw [glueWord_of_notMem _ x.2, glueWord_of_notMem _ x.2]; exact hne

/-- The word term of the designated interval acts as `A` on `𝓚_m`. -/
theorem wordAt_mul_inj_glueWord (h : a + wordLen m ≤ n) (A : Matrix (SignVec m) (SignVec m) ℂ) :
    wordAt n m a h A * inj (glueWord n m a) = inj (glueWord n m a) * (A ⊗ₖ 1) := by
  refine mul_inj_eq_kronecker_one (glueWord_injective h) (fun σ s ρ h0 => ?_) fun s s' ρ => ?_
  · obtain ⟨⟨s', hs'⟩, _, h3⟩ := wordAt_ne_zero h0
    exact ⟨s', eq_glueWord h hs' fun x hx => by rw [h3 x hx, glueWord_of_notMem _ hx]⟩
  · refine wordAt_apply_word (fun x hx => ?_) (window_glueWord h _) (window_glueWord h _)
    rw [glueWord_of_notMem _ hx, glueWord_of_notMem _ hx]

/-- The field and Ising terms on a word: `diag(s·v)` and a function of the rest. -/
theorem clOp_mul_inj_glueWord (h : a + wordLen m ≤ n) (γ : ℝ) (ω : Disorder n) :
    ∃ e : RestConfig (block n a (wordLen m)) → ℂ, clOp γ ω * inj (glueWord n m a) = inj (glueWord n m a) *
      (diagonal (fun s => (signDot s (effField γ ω m a h) : ℂ)) ⊗ₖ 1 + 1 ⊗ₖ diagonal e) := by
  let s₀ : SignVec m := fun _ => true
  refine ⟨fun ρ => ((clEnergy γ ω (glueWord n m a (s₀, ρ)) - signDot s₀ (effField γ ω m a h) : ℝ) : ℂ), ?_⟩
  rw [clOp_eq_diagonal]
  refine diagonal_mul_inj (glueWord_injective h) fun s ρ => ?_
  have := clEnergy_sub (h := h) γ ω (σ := glueWord n m a (s, ρ)) (τ := glueWord n m a (s₀, ρ))
    (fun x hx => by rw [glueWord_of_notMem _ hx, glueWord_of_notMem _ hx]) (window_glueWord h _) (window_glueWord h _)
  rw [← Complex.ofReal_add]
  congr 1
  simp only at this
  linarith

end Glue

namespace WordFamily

variable (F : WordFamily)

/-- A word term of another interval either misses the designated word or vanishes where that word occurs. -/
theorem wordAt_mem_rest {n m a m' a' : ℕ} (h : a + wordLen m ≤ n) (h' : a' + wordLen m' ≤ n)
    (hne : ¬(m' = m ∧ a' = a)) (A : Matrix (SignVec m') (SignVec m') ℂ) :
    wordAt n m' a' h' A ∈ restSubmodule (glueWord n m a) := by
  by_cases hd : Disjoint (block n a' (wordLen m')) (block n a (wordLen m))
  · exact mem_rest_of_supportedIn h hd (supportedIn_wordAt A)
  · refine mem_restSubmodule_of_zero fun σ p => ?_
    by_contra h0
    exact hne ((wordAt_ne_zero h0).2.1.unique (hasWord_glueWord h p) hd)

/-- A bridge without an end on the designated interval either misses the designated word or vanishes where that word
occurs. -/
theorem bridgeAt_mem_rest {n m a m' b c : ℕ} (h : a + wordLen m ≤ n) (hb : b + wordLen m' ≤ n)
    (hc : c + wordLen m' ≤ n) (hne : ¬(m' = m ∧ (b = a ∨ c = a))) :
    bridgeAt n m' b c hb hc ∈ restSubmodule (glueWord n m a) := by
  by_cases hd : Disjoint (block n b (wordLen m')) (block n a (wordLen m))
  · by_cases hd' : Disjoint (block n c (wordLen m')) (block n a (wordLen m))
    · exact mem_rest_of_supportedIn h (Finset.disjoint_union_left.2 ⟨hd, hd'⟩) (supportedIn_bridgeAt hb hc)
    · refine mem_restSubmodule_of_zero fun σ p => ?_
      by_contra h0
      have := (bridgeAt_ne_zero h0).2.2.2.1.unique (hasWord_glueWord h p) hd'
      exact hne ⟨this.1, Or.inr this.2⟩
  · refine mem_restSubmodule_of_zero fun σ p => ?_
    by_contra h0
    have := (bridgeAt_ne_zero h0).2.2.1.unique (hasWord_glueWord h p) hd
    exact hne ⟨this.1, Or.inl this.2⟩

/-- The operators that act on `𝓚_m ⊗ 𝓗_rest` as `1 ⊗ B`; membership of a term is the statement that it does not couple the
variable spins of the word on the designated interval to the rest of the chain.

Lines 719-722: every term of `H_n` other than the diagonal ones, `V_I`, and the bridges with `I` as an end has
this property. (For the diagonal terms see `clOp_mul_inj_glueWord`: they act as `diag(s·v) ⊗ 1 + 1 ⊗ diag`.) -/
theorem terms_mem_rest {n j a : ℕ} (hj : F.j₀ ≤ j) (h : a + wordLen (F.size j) ≤ n) (I : Interval n) :
    (I ≠ Interval.ofStartLen a (wordLen (F.size j)) (by unfold wordLen; omega) h →
      I.place (F.wordSum I.len) ∈ restSubmodule (glueWord n (F.size j) a)) ∧
    ((∀ r ∈ F.dist j, I.len = wordLen (F.size j) + r → (I.first : ℕ) ≠ a ∧ (I.first : ℕ) + r ≠ a) →
      I.place (F.bridgeSum I.len) ∈ restSubmodule (glueWord n (F.size j) a)) := by
  constructor
  · intro hI
    rcases F.place_wordSum I with h0 | ⟨i, hi, hl, he⟩
    · rw [h0]; exact zero_mem _
    · rw [he]
      refine wordAt_mem_rest h _ (fun hc => hI ?_) _
      have hl' : I.len = wordLen (F.size j) := by rw [hl, hc.1]
      rw [Interval.eq_ofStartLen (by unfold wordLen; omega) hl']
      simp only [hc.2]
  · intro hI
    rcases F.place_bridgeSum I with h0 | ⟨i, r, hi, hr, hl, he⟩
    · rw [h0]; exact zero_mem _
    · rw [he]
      refine bridgeAt_mem_rest h _ _ fun hc => ?_
      obtain rfl := F.size_inj i j hi hj hc.1
      have := hI r hr hl
      rcases hc.2 with h1 | h1
      · exact this.1 h1
      · exact this.2 h1

/-- Lines 725-730, for every word family: if no bridge with an end of length `k_m` fits into the chain
(`n ≤ 2 ^ ex j`), then on `𝓚_m ⊗ 𝓗_rest`, the word interval having `a` sites to its left,
`H_n = K(v,t) ⊗ 1 + 1 ⊗ H_rest`, with `v = effField`, `t = wordT`; the scalar `c_I` and the boundary fields are in `H_rest`.
`H_rest` is Hermitian and preserves the magnetization of the remaining spins. -/
theorem oneWord_split {j : ℕ} (hj : F.j₀ ≤ j) {n a : ℕ} (h : a + wordLen (F.size j) ≤ n) (hn : n ≤ 2 ^ F.ex j)
    (γ : ℝ) (ω : Disorder n) :
    ∃ Hr : Matrix (RestConfig (block n a (wordLen (F.size j)))) (RestConfig (block n a (wordLen (F.size j)))) ℂ,
      Hr.IsHermitian ∧ (∀ ρ ρ', restMag ρ ≠ restMag ρ' → Hr ρ ρ' = 0) ∧
        hamiltonian F.toW γ ω * inj (glueWord n (F.size j) a) = inj (glueWord n (F.size j) a) *
          (opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h) ⊗ₖ 1 + 1 ⊗ₖ Hr) := by
  set k := wordLen (F.size j) with hk
  have hk0 : 0 < k := by rw [hk]; unfold wordLen; omega
  set I₀ := Interval.ofStartLen a k hk0 h with hI₀
  have hlen : I₀.len = k := Interval.len_ofStartLen hk0 h
  -- the terms other than the diagonal ones and the word term of the designated interval
  have hR : (∑ I ∈ Finset.univ.erase I₀, ((γ ^ I.len * F.wordWt I.len * amplitude ω I : ℝ) : ℂ) •
        I.place (F.wordSum I.len)) +
      (∑ I : Interval n, ((γ ^ I.len * F.bridgeWt I.len * amplitude ω I : ℝ) : ℂ) • I.place (F.bridgeSum I.len)) ∈
        restSubmodule (glueWord n (F.size j) a) := by
    refine add_mem (sum_mem fun I hI => Submodule.smul_mem _ _ ((F.terms_mem_rest hj h I).1 (Finset.ne_of_mem_erase hI)))
      (sum_mem fun I _ => Submodule.smul_mem _ _ ((F.terms_mem_rest hj h I).2 fun r hr hl => ?_))
    exfalso
    have h1 := (Finset.mem_Ico.1 hr).1
    have h2 := I.first_add_len_le
    omega
  obtain ⟨B, hB⟩ := hR
  obtain ⟨e, he⟩ := clOp_mul_inj_glueWord h γ ω
  have hW : ((γ ^ I₀.len * F.wordWt I₀.len * amplitude ω I₀ : ℝ) : ℂ) • I₀.place (F.wordSum I₀.len) =
      (F.wordT γ ω j a h : ℂ) • wordAt n (F.size j) a h (opV (F.size j)) := by
    rw [place_ofStartLen, hlen, F.wordSum_eq hj rfl, placeAt_wordTerm rfl]
    rfl
  have key : hamiltonian F.toW γ ω * inj (glueWord n (F.size j) a) = inj (glueWord n (F.size j) a) *
      (opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h) ⊗ₖ 1 + 1 ⊗ₖ (diagonal e + B)) := by
    rw [hamiltonian_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ I₀), hW, add_assoc, add_assoc, Matrix.add_mul,
      Matrix.add_mul, he, hB, Matrix.smul_mul, wordAt_mul_inj_glueWord, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add]
    congr 1
    rw [opK, add_kronecker, kronecker_add, smul_kronecker]
    abel
  have hK : (opK (effField γ ω (F.size j) a h) (F.wordT γ ω j a h)).IsHermitian :=
    ((IsRealSymm.diagonal _).add (.smul _ (opV_isRealSymm _))).isHermitian
  obtain ⟨h1, h2⟩ := isHermitian_rest (glueWord_injective h) (F.hamiltonian_isRealSymm γ ω).isHermitian hK key
  refine ⟨_, h1, fun ρ ρ' hρ => ?_, key⟩
  rw [h2 (fun _ => true) ρ ρ' fun hc => hρ (by rw [hc])]
  by_contra h0
  have := preservesMagnetization_iff.1 (F.hamiltonian_preservesMagnetization γ ω) _ _ h0
  rw [magnetization_glueWord h, magnetization_glueWord h] at this
  exact hρ this

end WordFamily

/-- Lines 719-725: for `n ≥ 129` and `m = ⌈log₂ n⌉` we have `m ≥ 8`, the first `k_m` sites are in the chain, and no
interval of length `k_m + r`, `r ∈ 𝒟_m`, fits. -/
theorem clog_word_fits {n : ℕ} (hn : 129 ≤ n) :
    8 ≤ Nat.clog 2 n ∧ wordLen (Nat.clog 2 n) ≤ n ∧ n ≤ 2 ^ Nat.clog 2 n ∧
      ∀ r ∈ bridgeDist (Nat.clog 2 n), n < wordLen (Nat.clog 2 n) + r := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have h8 : 8 ≤ Nat.clog 2 n := by
    by_contra hc
    have : 2 ^ Nat.clog 2 n ≤ 2 ^ 7 :=
      Nat.pow_le_pow_right (by norm_num) (show Nat.clog 2 n ≤ 7 by omega)
    omega
  have h2 : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  refine ⟨h8, ?_, h1, fun r hr => ?_⟩
  · have key : ∀ m, 8 ≤ m → 4 * m + 10 ≤ 2 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ]; omega
    have := key _ h8
    unfold wordLen; omega
  · have := (Finset.mem_Ico.1 hr).1
    unfold wordLen; omega

end SpinCorrelations

end
