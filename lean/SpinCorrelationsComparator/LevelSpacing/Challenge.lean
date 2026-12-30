module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Level spacings and nearly degenerate pairs

Statements from M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon
2612.11597v1. Lemma 2.1, Proposition 2.2, and mathematical remarks of the introduction.

The definitions come first, with a few small theorems that occur inside them, then the theorems. Theorems that are
mentioned but not contained in this file are listed in `docs/COVERAGE.md`. Every theorem ends with `sorry` on purpose:
this file only fixes the statements. They are proved in the library `SpinCorrelations`, which `Solution.lean` imports.

Conventions. "Lines" are those of the TeX source `paper/tex/Spin_Correlations_20261229_1437_MST.tex`; numbers
such as (1.6) are those of the published PDF. The sites of a chain are `Fin n`, so the site `x ∈ [1,n]` of the paper has
the value `x - 1`. `true` is a spin up, `false` a spin down. Operators are complex matrices in the spin basis, and `‖·‖` is the
operator norm. Expectations of quantities whose measurability is part of the claim are integrals `∫⁻` with values in
`[0,∞]`. DHH is the paper of De Roeck, Hannani and Huveneers (arXiv:2612.37679v1).
-/

@[expose] public section

-- As in `lakefile.toml`; it is repeated here because the Palomar registry compiles this file without that file.
set_option backward.proofsInPublic true

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The value `±1` of a spin: `true` is `+`, `false` is `-` (lines 137, 216-217, 583). -/
def spin (b : Bool) : ℤ := if b then 1 else -1

/-- Spin configurations of a chain of `n` sites: the index set of the spin basis of
`(ℂ²)^{⊗ n}` (lines 135-137). -/
abbrev Config (n : ℕ) : Type := Fin n → Bool

/-- Operators on `(ℂ²)^{⊗ n}`, as matrices in the spin basis (lines 135-139). `‖·‖` is the
operator norm for the Euclidean norm (scope `Matrix.Norms.L2Operator`). -/
abbrev Op (n : ℕ) : Type := Matrix (Config n) (Config n) ℂ

/-- The basis vector `|σ⟩` (lines 211-217, 485). -/
def ket {ι : Type*} [DecidableEq ι] (σ : ι) : ι → ℂ := Pi.single σ 1

/-- The inner product `⟨φ, ψ⟩`, conjugate-linear in `φ` (lines 207-209). -/
def braket {ι : Type*} [Fintype ι] (φ ψ : ι → ℂ) : ℂ := star φ ⬝ᵥ ψ

/-- The rank-one operator `|φ⟩⟨ψ|` (lines 492-493, 611). -/
def ketbra {ι : Type*} (φ ψ : ι → ℂ) : Matrix ι ι ℂ := vecMulVec φ (star ψ)

/-- `Z_x`, the Pauli matrix `diag(1,-1)` acting on site `x` (lines 137-138). -/
def pauliZ {n : ℕ} (x : Fin n) : Op n := diagonal fun σ => ((spin (σ x) : ℤ) : ℂ)

/-- The total magnetization `∑ₓ Z_x` (lines 219-220, 226). -/
def totalZ (n : ℕ) : Op n := ∑ x, pauliZ x

/-- The `ℓ` spins of `σ` at the sites with values `a, …, a + ℓ - 1` (line 217). -/
def window {n : ℕ} (a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (σ : Config n) : Config ℓ :=
  fun i => σ ⟨a + i, by omega⟩

/-- The translate of an operator `A` on `ℓ` sites to the sites with values `a, …, a + ℓ - 1` of a chain
of `n` sites: `𝟙 ⊗ A ⊗ 𝟙` with `a` sites to the left (lines 139, 152-154, 217, 225). -/
def placeAt (n a : ℕ) {ℓ : ℕ} (h : a + ℓ ≤ n) (A : Op ℓ) : Op n := fun σ τ =>
  if ∀ x : Fin n, (x : ℕ) < a ∨ a + ℓ ≤ x → σ x = τ x then A (window a h σ) (window a h τ) else 0

/-- `B ⊗ 𝟙` for an operator `B` on the spins in `S` and the identity on the other spins
(line 139). -/
def onSites {n : ℕ} (S : Finset (Fin n)) (B : Matrix (S → Bool) (S → Bool) ℂ) : Op n := fun σ τ =>
  if ∀ x, x ∉ S → σ x = τ x then B (fun x => σ x) (fun x => τ x) else 0

/-- `O` is supported in the set of sites `S`: `O = O_S ⊗ 𝟙` (lines 139, 239, 370). For `S = ∅` these
are the scalars. -/
def SupportedIn {n : ℕ} (S : Finset (Fin n)) (O : Op n) : Prop :=
  ∃ B : Matrix (S → Bool) (S → Bool) ℂ, O = onSites S B

/-- Nonempty intervals `{first, …, last}` of the chain, single sites included (lines 136-137, 140). -/
@[ext]
structure Interval (n : ℕ) where
  /-- The leftmost site. -/
  first : Fin n
  /-- The rightmost site. -/
  last : Fin n
  /-- The interval is nonempty. -/
  le : first ≤ last
deriving DecidableEq

end SpinCorrelations

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Intervals are the ordered pairs of sites; used only to know that they are finitely many
(lines 136-137). -/
def equivSubtype (n : ℕ) : {p : Fin n × Fin n // p.1 ≤ p.2} ≃ Interval n where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun I := ⟨(I.first, I.last), I.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are finitely many intervals (lines 136-137). -/
instance instFintype (n : ℕ) : Fintype (Interval n) := Fintype.ofEquiv _ (equivSubtype n)

end SpinCorrelations.Interval

namespace SpinCorrelations.Interval

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- The set of sites of `I` (lines 136-137). -/
def sites (I : Interval n) : Finset (Fin n) := Finset.Icc I.first I.last

/-- The number of sites `|I|` (line 133). -/
def len (I : Interval n) : ℕ := (I.last : ℕ) - I.first + 1

/-- The interval fits in the chain (lines 136-137). -/
theorem first_add_len_le (I : Interval n) : (I.first : ℕ) + I.len ≤ n := by sorry

/-- The interval with `a` sites to its left and `ℓ ≥ 1` sites, `[a+1, a+ℓ]` in the paper
(lines 136-137). -/
def ofStartLen (a ℓ : ℕ) (hℓ : 0 < ℓ) (h : a + ℓ ≤ n) : Interval n where
  first := ⟨a, by omega⟩
  last := ⟨a + ℓ - 1, by omega⟩
  le := by simp only [Fin.mk_le_mk]; omega

/-- The operator `A` on `|I|` sites, translated to `I` (lines 152-154, 225). -/
def place (I : Interval n) (A : Op I.len) : Op n := placeAt n I.first I.first_add_len_le A

/-- An interval of the chain `J`, regarded as an interval of `[1,n]` (lines 152-155). -/
def shift (J : Interval n) (I : Interval J.len) : Interval n where
  first := ⟨J.first + I.first, by have := J.first_add_len_le; omega⟩
  last := ⟨J.first + I.last, by have := J.first_add_len_le; omega⟩
  le := by have : (I.first : ℕ) ≤ I.last := I.le; simp only [Fin.mk_le_mk]; omega

end SpinCorrelations.Interval

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The disorder on `[1,n]`: one number in `[0,1]` for each site (`h_x`) and one for each nonempty
interval (`ξ_I`, single sites included) (lines 140-141). -/
abbrev Disorder (n : ℕ) : Type := Fin n ⊕ Interval n → unitInterval

/-- The field `h_x ∈ [0,1]` (lines 131-141). -/
def field {n : ℕ} (ω : Disorder n) (x : Fin n) : ℝ := ω (Sum.inl x)

/-- The amplitude `ξ_I ∈ [0,1]` (lines 131-141). -/
def amplitude {n : ℕ} (ω : Disorder n) (I : Interval n) : ℝ := ω (Sum.inr I)

/-- The law of the disorder: all `h_x` and `ξ_I` independent and uniform on `[0,1]`
(lines 140-141). -/
noncomputable def disorderMeasure (n : ℕ) : Measure (Disorder n) := Measure.pi fun _ => volume

/-- The disorder inside `J`, regarded as disorder of a chain of `|J|` sites (lines 152-155). -/
def restrictDisorder {n : ℕ} (J : Interval n) (ω : Disorder n) : Disorder J.len
  | Sum.inl x => ω (Sum.inl ⟨J.first + x, by have := J.first_add_len_le; omega⟩)
  | Sum.inr I => ω (Sum.inr (J.shift I))

/-- A translation-covariant interaction: one matrix `W_ℓ` for each length; `W_I` is the translate of
`W_{|I|}` to `I` (lines 152-154, 225). The value at length `0` is never used. -/
abbrev Interaction : Type := (ℓ : ℕ) → Op ℓ

/-- The Hamiltonian `H_n = ∑ₓ h_x Z_x + ∑_I γ^{|I|} ξ_I W_I`, (1.1), lines 131-142. -/
noncomputable def hamiltonian (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n :=
  ∑ x, (field ω x : ℂ) • pauliZ x +
    ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)

/-- The restriction of (1.1) to the subinterval `J`, acting on the spins in `J`: only the terms with
`x ∈ J` and `I ⊆ J` (lines 152-155). `place_hamiltonianOn` is the check. -/
noncomputable def hamiltonianOn (W : Interaction) (γ : ℝ) {n : ℕ} (J : Interval n) (ω : Disorder n) :
    Op J.len :=
  hamiltonian W γ (restrictDisorder J ω)

/-- `gap A`: the minimum distance between two eigenvalues, counted with multiplicity (lines 144-145).
`{a, b} ≤ roots` means that `a` and `b` are two members of the multiset of eigenvalues, so `a = b` needs
multiplicity at least two. For a matrix of size `0` or `1` the set is empty and `gap` is the junk value `0`.
For `H_n` this occurs only for `n = 0`; for its neutral block it occurs for `n = 0` and for every odd `n`, so
bounds on the gap of that block assume `n` even. -/
noncomputable def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sInf {d | ∃ a b : ℂ, ({a, b} : Multiset ℂ) ≤ A.charpoly.roots ∧ d = ‖a - b‖}

/-- **Limited level attraction** in full, (1.2), lines 146-155: `C₀` and `ν > 0` do not depend on `n`,
and the bound holds for `H_n` and for its restriction to any subinterval `J`, with `C₀^{|J|}`. -/
def LLA (W : Interaction) (γ : ℝ) : Prop :=
  ∃ C₀ ν : ℝ, 0 < ν ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ C₀ ^ n * ε ^ ν) ∧
    ∀ (n : ℕ) (J : Interval n) (ε : ℝ), 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ C₀ ^ J.len * ε ^ ν

/-- `Cov_ψ(A,B) = ⟨ψ, ABψ⟩ - ⟨ψ, Aψ⟩⟨ψ, Bψ⟩` (lines 207-209). -/
def cov {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) : ℂ :=
  braket ψ ((A * B) *ᵥ ψ) - braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ)

/-- The Heisenberg evolution `τ_t(O) = e^{itH} O e^{-itH}` (lines 1685-1686). -/
noncomputable def heisenberg {n : ℕ} (H : Op n) (t : ℝ) (O : Op n) : Op n :=
  NormedSpace.exp ((Complex.I * t) • H) * O * NormedSpace.exp ((-(Complex.I * t)) • H)

/-- Sign vectors `s ∈ {-1,1}^m`, with `true = 1`, `false = -1`; the coordinate `s_j` of the paper is
the entry with value `j - 1` (lines 480-487). -/
abbrev SignVec (m : ℕ) : Type := Fin m → Bool

/-- `s^1 = (1,1,…,1)` (line 483). -/
def signFirst (m : ℕ) : SignVec m := fun _ => true

/-- `s^D = (1,-1,1,…,1)` (line 483). -/
def signLast (m : ℕ) : SignVec m := fun i => decide ((i : ℕ) ≠ 1)

/-- The sign vectors with first coordinate `+1` other than `s^1`, `s^D`, in increasing lexicographic
order for `-1 < 1`, first coordinate most significant (lines 480-484). -/
noncomputable def signRest (m : ℕ) : List (SignVec m) :=
  ((Finset.univ.filter fun s : Lex (SignVec m) =>
    (∀ i : Fin m, (i : ℕ) = 0 → ofLex s i = true) ∧
      ofLex s ≠ signFirst m ∧ ofLex s ≠ signLast m).sort (· ≤ ·)).map ofLex

/-- The enumeration `s^1, …, s^D`, `D = 2^{m-1}`, with the `1`-based index `j` of the paper:
`s^1` first, `s^D` last, the others in lexicographic order (lines 480-484). Values of `j` outside
`1..D` are never used. -/
noncomputable def signSeq (m j : ℕ) : SignVec m :=
  (signFirst m :: (signRest m ++ [signLast m])).getD (j - 1) (signFirst m)

/-- `p_j = 2^{-1/2}(|s^j⟩ + |-s^j⟩)`, (2.2), lines 487-490. -/
noncomputable def pVec (m j : ℕ) : SignVec m → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket (signSeq m j) + ket fun i => !signSeq m j i)

/-- `q_j = 2^{-1/2}(|s^j⟩ - |-s^j⟩)`, (2.2), lines 487-490. -/
noncomputable def qVec (m j : ℕ) : SignVec m → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket (signSeq m j) - ket fun i => !signSeq m j i)

/-- `V = ∑_{j=1}^{D-1} (|p_{j+1}⟩⟨q_j| + |q_j⟩⟨p_{j+1}|)`, (2.3), lines 492-496. -/
noncomputable def opV (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  ∑ j ∈ Finset.Ico 1 (2 ^ (m - 1)),
    (ketbra (pVec m (j + 1)) (qVec m j) + ketbra (qVec m j) (pVec m (j + 1)))

/-- The linear form `s · v` (lines 498-508). -/
def signDot {m : ℕ} (s : SignVec m) (v : Fin m → ℝ) : ℝ := ∑ i, (spin (s i) : ℝ) * v i

/-- `K(v,t) = diag_s(s·v) + tV`, (2.4), lines 498-502. -/
noncomputable def opK {m : ℕ} (v : Fin m → ℝ) (t : ℝ) : Matrix (SignVec m) (SignVec m) ℂ :=
  diagonal (fun s => (signDot s v : ℂ)) + (t : ℂ) • opV m

/-- `M = diag(d_1,…,d_D) + tS`, `d_j = s^j·v`, `S_{ij} = 1_{i=j+1}`, (2.5), lines 503-511.
Rows and columns are `0`-based: entry `(i,j)` here is entry `(i+1,j+1)` there. -/
noncomputable def matM {m : ℕ} (v : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℂ := fun i j =>
  (if i = j then (signDot (signSeq m (i + 1)) v : ℂ) else 0) +
    (t : ℂ) * (if (i : ℕ) = j + 1 then 1 else 0)

/-- `P_0`, the orthogonal projection onto the span of `p_1`, `q_D` (line 512). -/
noncomputable def projP0 (m : ℕ) : Matrix (SignVec m) (SignVec m) ℂ :=
  ketbra (pVec m 1) (pVec m 1) + ketbra (qVec m (2 ^ (m - 1))) (qVec m (2 ^ (m - 1)))

/-- `s_min(M)`: the least singular value, i.e. the least square root of an eigenvalue of `M* M`
(lines 521-529). -/
noncomputable def sMin {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ⨅ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- `k_m = 4m + 10` (line 571). -/
def wordLen (m : ℕ) : ℕ := 4 * m + 10

/-- `𝒟_m = {2^m, …, 2^{m+1} - 1}` (line 571). -/
def bridgeDist (m : ℕ) : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))

/-- The letters of `w_m(s) = (+,+,+,+,-) ∏_j (s_j,-s_j,+,-) (+,-,-,-,-)`, (2.11), lines 572-578. -/
def wordList {m : ℕ} (s : SignVec m) : List Bool :=
  [true, true, true, true, false] ++
    (List.ofFn s).flatMap (fun b => [b, !b, true, false]) ++
      [true, false, false, false, false]

/-- A word has `k_m` letters (lines 570-572). -/
theorem wordList_length {m : ℕ} (s : SignVec m) : (wordList s).length = wordLen m := by sorry

/-- The word `w_m(s)` as a configuration of `k_m` spins (lines 572-583). -/
def word {m : ℕ} (s : SignVec m) : Config (wordLen m) :=
  fun i => (wordList s).get (i.cast (wordList_length s).symm)

/-- The isometry `|s⟩ ↦ |w_m(s)⟩` onto `𝓚_m`, the span of the `|w_m(s)⟩` (lines 596-600). -/
def wordIso (m : ℕ) : Matrix (Config (wordLen m)) (SignVec m) ℂ :=
  fun σ s => if σ = word s then 1 else 0

/-- An operator on `𝓚_m`, extended by zero on the orthogonal complement (lines 603-604). -/
def wordOp {m : ℕ} (A : Matrix (SignVec m) (SignVec m) ℂ) : Op (wordLen m) :=
  wordIso m * A * (wordIso m)ᴴ

/-- `P_I` for the word interval `I` of length `k_m` with `a` sites to its left: the projection onto `𝓚_m`
on `I`, tensored with the identity elsewhere (lines 602-603). -/
def wordProjAt (n m a : ℕ) (h : a + wordLen m ≤ n) : Op n :=
  placeAt n a h (wordOp (1 : Matrix (SignVec m) (SignVec m) ℂ))

/-- `V_I` for the word interval `I` of length `k_m` with `a` sites to its left: the operator `V` of (2.3) on `𝓚_m`,
extended by zero, on `I`, tensored with the identity elsewhere (lines 603-604). -/
noncomputable def wordVAt (n m a : ℕ) (h : a + wordLen m ≤ n) : Op n :=
  placeAt n a h (wordOp (opV m))

/-- `Ω_m = (p_1 ⊗ p_1 + q_D ⊗ q_D)/√2` in `𝓚_m ⊗ 𝓚_m`, (2.12), lines 610-613. -/
noncomputable def omegaVec (m : ℕ) : Config (wordLen m) × Config (wordLen m) → ℂ := fun στ =>
  ((√2 : ℝ) : ℂ)⁻¹ *
    ((wordIso m *ᵥ pVec m 1) στ.1 * (wordIso m *ᵥ pVec m 1) στ.2 +
      (wordIso m *ᵥ qVec m (2 ^ (m - 1))) στ.1 * (wordIso m *ᵥ qVec m (2 ^ (m - 1))) στ.2)

/-- `B_ends ⊗ 𝟙_middle` on `ℓ` sites, for `B` on two copies of `k` spins: the ends are the first and the
last `k` sites (lines 610-614). Used only when the ends are disjoint, `2k ≤ ℓ`. -/
def onEnds {ℓ k : ℕ} (h : k ≤ ℓ)
    (B : Matrix (Config k × Config k) (Config k × Config k) ℂ) : Op ℓ := fun σ τ =>
  if ∀ x : Fin ℓ, k ≤ x → x + k < ℓ → σ x = τ x then
    B (window 0 (by omega) σ, window (ℓ - k) (by omega) σ)
      (window 0 (by omega) τ, window (ℓ - k) (by omega) τ)
  else 0

/-- Rule 1 for words `w_m`: `V_F` if `|F| = ℓ` equals `k_m`, else zero (lines 604-608). -/
noncomputable def wordTerm (m ℓ : ℕ) : Op ℓ :=
  if h : ℓ = wordLen m then placeAt ℓ 0 (by omega) (wordOp (opV m)) else 0

/-- Rule 2 for words `w_m`, without the factor `λ`: `|Ω_m⟩⟨Ω_m|_ends ⊗ 𝟙_middle` if `|F| = ℓ` equals
`k_m + r` for some `r ∈ 𝒟`, else zero, (2.12), lines 609-614. -/
noncomputable def bridgeTerm (m : ℕ) (𝒟 : Finset ℕ) (ℓ : ℕ) : Op ℓ :=
  if h : ∃ r ∈ 𝒟, ℓ = wordLen m + r then
    onEnds (k := wordLen m) (by obtain ⟨r, -, hr⟩ := h; omega) (ketbra (omegaVec m) (omegaVec m))
  else 0

/-- **The interaction `W(λ)`** (lines 604-616): `W_1 = Z`, `W_2 = Z ⊗ Z`, and for `ℓ > 2` the word term
plus `λ` times the bridge term. The sum is over `m ≥ 8`; since `k_m > m`, the terms with `m > ℓ` are zero,
and at most one `m` contributes to each rule. -/
noncomputable def mainW (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => ∑ m ∈ Finset.Icc 8 (ℓ + 3),
      (wordTerm m (ℓ + 3) + (lam : ℂ) • bridgeTerm m (bridgeDist m) (ℓ + 3))

/-- `f_x = h_x + γ ξ_{x}` for the site with value `x` (line 662). -/
noncomputable def siteField {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) (h : x + 1 ≤ n) : ℝ :=
  field ω ⟨x, h⟩ + γ * amplitude ω (Interval.ofStartLen x 1 one_pos h)

/-- `b_x = γ² ξ_[x,x+1]` for the sites with values `x`, `x + 1` (line 662). -/
noncomputable def bondCoupling {n : ℕ} (γ : ℝ) (ω : Disorder n) (x : ℕ) (h : x + 2 ≤ n) : ℝ :=
  γ ^ 2 * amplitude ω (Interval.ofStartLen x 2 two_pos h)

/-- `v_j = f_{a_j} - f_{a_j+1} - b_{a_j-1} - b_{a_j+1}`, (2.16), lines 663-677, for the word interval of
length `k_m` with `a` sites to its left. With `j` `0`-based, `a_j` has value `a + 5 + 4j`. -/
noncomputable def effField {n : ℕ} (γ : ℝ) (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) :
    Fin m → ℝ := fun j =>
  siteField γ ω (a + 5 + 4 * j) (by unfold wordLen at h; omega) -
    siteField γ ω (a + 6 + 4 * j) (by unfold wordLen at h; omega) -
    bondCoupling γ ω (a + 4 + 4 * j) (by unfold wordLen at h; omega) -
    bondCoupling γ ω (a + 6 + 4 * j) (by unfold wordLen at h; omega)

/-- The amplitude `ξ_I` of the word interval `I` of length `k_m` with `a` sites to its left. In (2.16)
`t = γ^{k_m} ξ_I`; in the fast family there is the further factor `w_{k_m}` (lines 674-677, 1779). -/
noncomputable def wordAmplitude {n : ℕ} (ω : Disorder n) (m a : ℕ) (h : a + wordLen m ≤ n) : ℝ :=
  amplitude ω (Interval.ofStartLen a (wordLen m) (by unfold wordLen; omega) h)

/-- No interaction: `H_n = ∑ₓ h_x Z_x` (lines 91-96). -/
def freeW : Interaction := fun _ => 0

/-- The energy `∑ₓ h_x σ_x` of a spin configuration in the fields alone (lines 91-96, 104-120). -/
noncomputable def freeEnergy {n : ℕ} (ω : Disorder n) (σ : Config n) : ℝ :=
  ∑ x, field ω x * (spin (σ x) : ℝ)

/-- The normalized sum (`plus = true`) or difference of two basis vectors (lines 105-107). -/
noncomputable def superposition {n : ℕ} (σ τ : Config n) (plus : Bool) : Config n → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (ket σ + ((spin plus : ℤ) : ℂ) • ket τ)

/-- `P` is the spectral projection of `A` for the set `S` of real numbers: it fixes the eigenvectors
with eigenvalue in `S` and annihilates the others (line 528). For Hermitian `A` this determines `P`. -/
def IsSpectralProjection {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (S : Set ℝ)
    (P : Matrix ι ι ℂ) : Prop :=
  ∀ (E : ℝ) (ψ : ι → ℂ), A *ᵥ ψ = (E : ℂ) • ψ → (E ∈ S → P *ᵥ ψ = ψ) ∧ (E ∉ S → P *ᵥ ψ = 0)

/-- `ΔΦ_I = γ^{|I|} ξ_I (W_I(λ) - W_I(0))` (lines 279-280). -/
noncomputable def deltaPhi (lam γ : ℝ) {n : ℕ} (ω : Disorder n) (I : Interval n) : Op n :=
  ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • (I.place (mainW lam I.len) - I.place (mainW 0 I.len))

/-- An operator `A` on `𝓚_m`, extended by zero, on the word interval with `a` sites to its left, tensored with the
identity (lines 602-604). -/
noncomputable def wordAt (n m a : ℕ) (h : a + wordLen m ≤ n) (A : Matrix (SignVec m) (SignVec m) ℂ) : Op n :=
  placeAt n a h (wordOp A)

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-- The places `(m, a)` for a word in a chain of `n` sites: `m ≥ 8`, and `a` sites to the left of the word
interval of length `k_m` (lines 569-576, 601-603). -/
abbrev WordPlace (n : ℕ) : Type := {p : ℕ × ℕ // 8 ≤ p.1 ∧ p.2 + wordLen p.1 ≤ n}

/-- The joint eigenspace, within the sector of zero magnetization, of all the projections `P_I`, with the
eigenvalue `1` where `e` is `true` and `0` where it is `false` (lines 306-311). -/
noncomputable def neutralWordSpace (n : ℕ) (e : WordPlace n → Bool) : Submodule ℂ (Config n → ℂ) :=
  LinearMap.ker (toLin' (totalZ n)) ⊓
    ⨅ p : WordPlace n, Module.End.eigenspace (toLin' (wordProjAt n p.1.1 p.1.2 p.2.2))
      (if e p then 1 else 0)

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The hypotheses of Proposition 2.2 on the laws of `v` and `t` (lines 798-800), literally: the law
of `v` has bounded support and a bounded density that is bounded from below by a positive constant near the
origin; `t` is positive and bounded above (almost surely). `‖v‖` is the maximum norm. -/
structure IsAdmissibleLaw {m : ℕ} (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ) : Prop where
  bounded_support : ∃ r : ℝ, ∀ᵐ v ∂μv, ‖v‖ ≤ r
  density : ∃ f : (Fin m → ℝ) → ℝ≥0∞, Measurable f ∧ μv = volume.withDensity f ∧
    (∃ B : ℝ, ∀ᵐ v, f v ≤ ENNReal.ofReal B) ∧
      ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᵐ v, ‖v‖ < δ → ENNReal.ofReal κ ≤ f v
  pos : ∀ᵐ t ∂μt, 0 < t
  bounded_above : ∃ t₁ : ℝ, ∀ᵐ t ∂μt, t ≤ t₁

/-- `F(v) = ∏_{j=1}^D |s^j · v|`, `D = 2^{m-1}`, (2.29), lines 825-829. -/
noncomputable def formProduct {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (2 ^ (m - 1)), |signDot (signSeq m j) v|

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Remarks of the introduction -/

/-- Without interactions each `Z_x` is conserved (lines 91-93). -/
theorem free_conserved (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ) (x : Fin n) :
    heisenberg (hamiltonian freeW γ ω) t (pauliZ x) = pauliZ x := by sorry

/-- Without interactions, almost surely every normalized eigenvector is a phase times a vector of the
spin basis, hence a product state, and `Cov(A,B) = 0` for all observables with disjoint supports
(lines 93-96). -/
theorem free_eigenvectors (γ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, ∀ ψ : Config n → ℂ, braket ψ ψ = 1 →
      (∃ E : ℝ, hamiltonian freeW γ ω *ᵥ ψ = (E : ℂ) • ψ) →
        (∃ (σ : Config n) (c : ℂ), ‖c‖ = 1 ∧ ψ = c • ket σ) ∧
          ∀ (S T : Finset (Fin n)) (A B : Op n), Disjoint S T → SupportedIn S A → SupportedIn T B →
            cov ψ A B = 0 := by sorry

/-- If `σ`, `τ` differ at `x ≠ y`, then in either superposition `Z_x` and `Z_y` have mean zero, that is, the
values `±1` are equally likely, `Z_x Z_y` is constant, and the absolute covariance is one
(lines 104-110). -/
theorem superposition_cov {n : ℕ} (σ τ : Config n) (x y : Fin n) (hxy : x ≠ y) (hx : σ x ≠ τ x)
    (hy : σ y ≠ τ y) (plus : Bool) :
    braket (superposition σ τ plus) (superposition σ τ plus) = 1 ∧
      braket (superposition σ τ plus) (pauliZ x *ᵥ superposition σ τ plus) = 0 ∧
      braket (superposition σ τ plus) (pauliZ y *ᵥ superposition σ τ plus) = 0 ∧
      (pauliZ x * pauliZ y) *ᵥ superposition σ τ plus =
        ((spin (σ x) * spin (σ y) : ℤ) : ℂ) • superposition σ τ plus ∧
      ‖cov (superposition σ τ plus) (pauliZ x) (pauliZ y)‖ = 1 := by sorry

/-- Replacing the eigenvectors `|σ⟩`, `|τ⟩` of the free Hamiltonian by their normalized sum and difference,
with the same eigenvalues and all other eigenvectors kept, changes the Hamiltonian in norm by at most
`|E_σ - E_τ|` (lines 110-113). -/
theorem superposition_perturbation (γ : ℝ) {n : ℕ} (ω : Disorder n) (σ τ : Config n)
    (hne : σ ≠ τ) :
    ∃ H' : Op n, H'.IsHermitian ∧
      H' *ᵥ superposition σ τ true = (freeEnergy ω σ : ℂ) • superposition σ τ true ∧
      H' *ᵥ superposition σ τ false = (freeEnergy ω τ : ℂ) • superposition σ τ false ∧
      (∀ ρ, ρ ≠ σ → ρ ≠ τ → H' *ᵥ ket ρ = (freeEnergy ω ρ : ℂ) • ket ρ) ∧
      ‖H' - hamiltonian freeW γ ω‖ ≤ |freeEnergy ω σ - freeEnergy ω τ| := by sorry

/-- `n` noninteracting spins have `2^n` eigenvalues in `[-n,n]`, so the minimum spacing is at most
`2n/(2^n - 1)` (lines 117-120). -/
theorem free_gap_le (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Disorder n) :
    (hamiltonian freeW γ ω).charpoly.roots.card = 2 ^ n ∧
      (∀ E ∈ (hamiltonian freeW γ ω).charpoly.roots, E.im = 0 ∧ |E.re| ≤ n) ∧
      gap (hamiltonian freeW γ ω) ≤ 2 * n / (2 ^ n - 1) := by sorry

/-- If all `W_I` are diagonal in the spin basis, two given levels are closer than `ε` with probability at
most `ε` (lines 167-173). -/
theorem diagonal_pair_bound {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian)
    (hdiag : ∀ ℓ, (W ℓ).IsDiag) (γ : ℝ) {n : ℕ} {σ τ : Config n} (hne : σ ≠ τ) {ε : ℝ} (hε : 0 < ε) :
    (disorderMeasure n).real
      {ω | ‖hamiltonian W γ ω σ σ - hamiltonian W γ ω τ τ‖ < ε} ≤ ε := by sorry

/-- If all `W_I` are diagonal in the spin basis, (1.2) holds with `C₀ = 4` and `ν = 1`, also for the
restrictions to subintervals (lines 167-174). -/
theorem diagonal_lla {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) (hdiag : ∀ ℓ, (W ℓ).IsDiag)
    (γ : ℝ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian W γ ω) < ε} ≤ 4 ^ n * ε) ∧
    (∀ (n : ℕ) (J : Interval n) (ε : ℝ), 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonianOn W γ J ω) < ε} ≤ 4 ^ J.len * ε) ∧
    LLA W γ := by sorry

/-! ## The doublet lemma, Lemma 2.1 -/

/-- `s^1, …, s^D` enumerates the sign vectors with first coordinate `+1`, once each (lines 480-484). -/
theorem signSeq_bijOn {m : ℕ} (hm : 2 ≤ m) :
    Set.BijOn (signSeq m) (Set.Icc 1 (2 ^ (m - 1)))
      {s | ∀ i : Fin m, (i : ℕ) = 0 → s i = true} := by sorry

/-- `s^1 = (1,…,1)` and `s^D = (1,-1,1,…,1)`, (2.1), lines 480-483. -/
theorem signSeq_first_last {m : ℕ} (hm : 2 ≤ m) :
    signSeq m 1 = signFirst m ∧ signSeq m (2 ^ (m - 1)) = signLast m := by sorry

/-- `P_0` is an orthogonal projection (line 512). -/
theorem projP0_isProjection {m : ℕ} (hm : 2 ≤ m) :
    (projP0 m).IsHermitian ∧ projP0 m * projP0 m = projP0 m := by sorry

/-- For Hermitian `A` there is exactly one spectral projection, and it is an orthogonal projection
(line 528). -/
theorem existsUnique_isSpectralProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Set ℝ) :
    ∃! P : Matrix ι ι ℂ, IsSpectralProjection A S P ∧ P.IsHermitian ∧ P * P = P := by sorry

/-- **Doublet lemma**, Lemma 2.1, lines 521-529. Let `D = 2^{m-1}`, `|d_j| ≤ qt` for `1 ≤ j ≤ D`,
`0 < q < 1/4`. Counted with multiplicity, the eigenvalues of `K(v,t)` are `σ`, `-σ` with
`σ = s_min(M) ≤ t q^D`, and `2D - 2` others, each within `qt` of `t` or `-t`. The spectral projection `P` of
the central pair satisfies `‖P - P_0‖ ≤ 2q`. -/
theorem doublet {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hq4 : q < 1 / 4)
    (hd : ∀ j, 1 ≤ j → j ≤ 2 ^ (m - 1) → |signDot (signSeq m j) v| ≤ q * t) :
    sMin (matM v t) ≤ t * q ^ (2 ^ (m - 1)) ∧
      (∃ others : Multiset ℝ,
        (opK v t).charpoly.roots =
          (({sMin (matM v t), -sMin (matM v t)} + others : Multiset ℝ)).map Complex.ofReal ∧
        others.card = 2 * 2 ^ (m - 1) - 2 ∧
        ∀ E ∈ others, |E - t| ≤ q * t ∨ |E + t| ≤ q * t) ∧
      ∃ P, IsSpectralProjection (opK v t) {sMin (matM v t), -sMin (matM v t)} P ∧
        ‖P - projP0 m‖ ≤ 2 * q := by sorry

/-- `V_I` is the operator `V` of (2.3) placed on the word interval `I` (lines 603-604). -/
theorem wordVAt_eq (n m a : ℕ) (h : a + wordLen m ≤ n) : wordVAt n m a h = wordAt n m a h (opV m) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-! ## Proposition 2.2: the exponent of small spacings -/

/-- The two spacings are measurable functions of `(v,t)`, so the events in Proposition 2.2 are events (lines
802-806). -/
theorem measurable_spacings (m : ℕ) :
    (Measurable fun p : (Fin m → ℝ) × ℝ => sMin (matM p.1 p.2)) ∧
      Measurable fun p : (Fin m → ℝ) × ℝ => gap (opK p.1 p.2) := by sorry

/-- The hypotheses can be met, with `t` bounded away from zero. -/
theorem exists_isAdmissibleLaw (m : ℕ) :
    ∃ (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ), IsProbabilityMeasure μv ∧ IsProbabilityMeasure μt ∧
      IsAdmissibleLaw μv μt ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t := by sorry

/-- **Proposition 2.2**, lines 797-807, for `m ≥ 3` (line 792) and `D = 2^{m-1}`. The constants depend
only on `m` and the two laws: they are chosen before the probability space and the independent variables
`v`, `t` with these laws. The second part assumes in addition that `t` is bounded away from zero. -/
theorem smallSpacing_exponent {m : ℕ} (hm : 3 ≤ m) (μv : Measure (Fin m → ℝ)) (μt : Measure ℝ)
    (hlaw : IsAdmissibleLaw μv μt) :
    (∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
        P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ∧
          P.real {ω | 2 * sMin (matM (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) ∧
    ((∃ t₀ : ℝ, 0 < t₀ ∧ ∀ᵐ t ∂μt, t₀ ≤ t) →
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (v : Ω → Fin m → ℝ) (t : Ω → ℝ), AEMeasurable v P → AEMeasurable t P →
          P.map v = μv → P.map t = μt → ProbabilityTheory.IndepFun v t P →
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤ P.real {ω | gap (opK (v ω) (t ω)) < ε} ∧
            P.real {ω | gap (opK (v ω) (t ω)) < ε} ≤ C * ε ^ ((m : ℝ) / 2 ^ (m - 1))) := by sorry

/-- The two central eigenvalues of `K(v,t)` are `s_min(M)` and `-s_min(M)`: with multiplicity, `D - 1` of the
other eigenvalues are at least `s_min(M)` and `D - 1` are at most `-s_min(M)`. So `2 s_min(M)` is the spacing
of the two central eigenvalues (lines 532-533, 803, 922-924). -/
theorem opK_central_levels {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) (t : ℝ) :
    ∃ upper : Multiset ℝ, upper.card = 2 ^ (m - 1) - 1 ∧ (∀ E ∈ upper, sMin (matM v t) ≤ E) ∧
      (opK v t).charpoly.roots =
        (({sMin (matM v t), -sMin (matM v t)} + (upper + upper.map fun E => -E) :
          Multiset ℝ)).map Complex.ofReal := by sorry

/-- Lines 922-925: (2.26) holds for the spacing `2 s_min(M)` of the two central eigenvalues of `K` with
the parameters (2.16) of a word interval in the chain. The constants depend only on `m` and `γ`, not on
the length `n` of the chain or on the position `a` of the word. -/
theorem centralSpacing_exponent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {m : ℕ} (hm : 8 ≤ m) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (n a : ℕ) (h : a + wordLen m ≤ n) (ε : ℝ), 0 < ε → ε < ε₀ →
        c * ε ^ ((m : ℝ) / 2 ^ (m - 1)) ≤
            (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ∧
          (disorderMeasure n).real {ω | 2 * sMin (matM (effField γ ω m a h)
              (γ ^ wordLen m * wordAmplitude ω m a h)) < ε} ≤
            C * ε ^ ((m : ℝ) / 2 ^ (m - 1)) := by sorry

/-- For `m = 2`, `F(v) = |v_1² - v_2²|` (line 919). -/
theorem formProduct_two (v : Fin 2 → ℝ) : formProduct v = |v 0 ^ 2 - v 1 ^ 2| := by sorry

/-- For `m = 2` the integral `∫₀¹ r^{i - 1 - m 2^{i-m}} dr` of lines 909-912 at `i = 1` has exponent `-1` and
diverges logarithmically (lines 918-919). -/
theorem exponentIntegral_two :
    ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2) = -1) ∧
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2))) = ⊤ ∧
      ∀ η : ℝ, 0 < η → η < 1 →
        ∫ r in η..1, r ^ ((1 : ℝ) - 1 - 2 * 2 ^ ((1 : ℝ) - 2)) = Real.log (1 / η) := by sorry

/-- For `m = 2` the volume estimate of line 852 fails, "as is also seen from `F(v) = |v_1² - v_2²|`"
(lines 918-919): `{F < b}` has infinite area for every `b > 0`, and inside the square `[-1,1]²` its area is
not `O(b)` as `b ↓ 0`. -/
theorem formProduct_two_sublevel :
    (∀ b : ℝ, 0 < b → volume {v : Fin 2 → ℝ | formProduct v < b} = ⊤) ∧
      Tendsto (fun b : ℝ => volume {v : Fin 2 → ℝ | ‖v‖ ≤ 1 ∧ formProduct v < b} / ENNReal.ofReal b)
        (𝓝[>] 0) (𝓝 ⊤) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## The size of the perturbation -/

/-- (1.7), lines 277-284: for `0 < b < |log γ|`,
`sup_x ∑_{I ∋ x} e^{b|I|} ‖ΔΦ_I‖ ≤ λ ∑_{ℓ ≥ 298} ℓ (e^b γ)^ℓ`, and the series converges. -/
theorem deltaPhi_bound {lam γ b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hb : 0 < b) (hbγ : b < |Real.log γ|) :
    Summable (fun ℓ : {ℓ : ℕ // 298 ≤ ℓ} => (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ)) ∧
      ∀ (n : ℕ) (ω : Disorder n) (x : Fin n),
        ∑ I : Interval n with x ∈ I.sites, Real.exp (b * I.len) * ‖deltaPhi lam γ ω I‖ ≤
          lam * ∑' ℓ : {ℓ : ℕ // 298 ≤ ℓ}, (ℓ : ℝ) * (Real.exp b * γ) ^ (ℓ : ℕ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter Topology

/-! ## Invariant subspaces -/

/-- The projections `P_I` recording the occurrence of a word on `I` commute with `H_n`, for every `λ`, with the
total magnetization, and with each other (lines 306-309, 639-649). -/
theorem wordProjAt_commute {n m a : ℕ} (hm : 8 ≤ m) (h : a + wordLen m ≤ n) :
    (∀ (lam γ : ℝ) (ω : Disorder n), Commute (wordProjAt n m a h) (hamiltonian (mainW lam) γ ω)) ∧
      Commute (wordProjAt n m a h) (totalZ n) ∧
      ∀ (m' a' : ℕ) (h' : a' + wordLen m' ≤ n),
        Commute (wordProjAt n m a h) (wordProjAt n m' a' h') := by sorry

/-- Membership in the joint eigenspace, written out. -/
theorem mem_neutralWordSpace {n : ℕ} {e : WordPlace n → Bool} {ψ : Config n → ℂ} :
    ψ ∈ neutralWordSpace n e ↔ totalZ n *ᵥ ψ = 0 ∧
      ∀ p : WordPlace n, wordProjAt n p.1.1 p.1.2 p.2.2 *ᵥ ψ = (if e p then (1 : ℂ) else 0) • ψ := by sorry

/-- Even within the sector of zero magnetization, the joint eigenspaces of the word projections give a
decomposition into invariant subspaces (lines 306-311): they are independent, their sum is the whole
sector, and `H_n` maps each of them into itself, for every `λ`. The last clause, not printed, says that the
decomposition is not trivial: for `n` even each projection takes both eigenvalues in the sector. -/
theorem neutralWordSpace_decomposition (n : ℕ) :
    iSupIndep (neutralWordSpace n) ∧
      ⨆ e, neutralWordSpace n e = LinearMap.ker (toLin' (totalZ n)) ∧
      (∀ (lam γ : ℝ) (ω : Disorder n) (e : WordPlace n → Bool), ∀ ψ ∈ neutralWordSpace n e,
        hamiltonian (mainW lam) γ ω *ᵥ ψ ∈ neutralWordSpace n e) ∧
      (Even n → ∀ (p : WordPlace n) (b : Bool), ∃ e, e p = b ∧ neutralWordSpace n e ≠ ⊥) := by sorry

end SpinCorrelations

end
