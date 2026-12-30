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
# Quasi-local diagonalization and its obstruction

Statements from M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon
2612.11597v1. The conclusions of De Roeck, Hannani and Huveneers at `λ = 0`, and Proposition 1.2 with its consequences at `λ > 0`.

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

/-- `A` preserves the total magnetization, i.e. commutes with `∑ₓ Z_x` (line 226). -/
def PreservesMagnetization {n : ℕ} (A : Op n) : Prop := Commute A (totalZ n)

/-- The eigenvalue of `∑ₓ Z_x` on `|σ⟩` (lines 219-220). -/
def magnetization {n : ℕ} (σ : Config n) : ℤ := ∑ x, spin (σ x)

/-- Configurations of magnetization zero: a basis of the neutral sector (lines 219-220).
The type is empty for odd `n`; the paper uses it only for `n` even. -/
abbrev NeutralConfig (n : ℕ) : Type := {σ : Config n // magnetization σ = 0}

/-- The block of `A` on the neutral sector (lines 219-220, 253-255). It is the restriction of `A` to
that sector when `A` preserves the magnetization. -/
def neutralPart {n : ℕ} (A : Op n) : Matrix (NeutralConfig n) (NeutralConfig n) ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- A real symmetric matrix, as a complex matrix (lines 225, 492). -/
def IsRealSymm {ι : Type*} (A : Matrix ι ι ℂ) : Prop := Aᵀ = A ∧ ∀ i j, (A i j).im = 0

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

/-- The σ-algebra generated by `h_x`, `x ∈ S`, and `ξ_J`, `J ⊆ S` (lines 355-356).
For an interval `I` use `S = I.sites`. -/
@[instance_reducible]
def disorderSigma {n : ℕ} (S : Finset (Fin n)) : MeasurableSpace (Disorder n) :=
  (⨆ x ∈ S, MeasurableSpace.comap (fun ω : Disorder n => field ω x) inferInstance) ⊔
    ⨆ J : Interval n, ⨆ _ : J.sites ⊆ S,
      MeasurableSpace.comap (fun ω : Disorder n => amplitude ω J) inferInstance

open Classical in
/-- The random set `𝓡 = ⋃ {I : B_I occurs}` for a family of events `B_I` (lines 352, 941). -/
noncomputable def coveredSites {n : ℕ} (B : Interval n → Set (Disorder n)) (ω : Disorder n) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ I : Interval n, ω ∈ B I ∧ x ∈ I.sites

/-- `ℓ_n(S) = |S \ 𝓡|` (lines 356-357). -/
def uncovered {n : ℕ} (R S : Finset (Fin n)) : ℕ := (S \ R).card

/-- `J` is a connected component of the set of sites `R`: a maximal interval contained in `R`
(lines 1040-1043). -/
def IsComponent {n : ℕ} (R : Finset (Fin n)) (J : Interval n) : Prop :=
  J.sites ⊆ R ∧ ∀ J' : Interval n, J.sites ⊆ J'.sites → J'.sites ⊆ R → J' = J

/-- A translation-covariant interaction: one matrix `W_ℓ` for each length; `W_I` is the translate of
`W_{|I|}` to `I` (lines 152-154, 225). The value at length `0` is never used. -/
abbrev Interaction : Type := (ℓ : ℕ) → Op ℓ

/-- The Hamiltonian `H_n = ∑ₓ h_x Z_x + ∑_I γ^{|I|} ξ_I W_I`, (1.1), lines 131-142. -/
noncomputable def hamiltonian (W : Interaction) (γ : ℝ) {n : ℕ} (ω : Disorder n) : Op n :=
  ∑ x, (field ω x : ℂ) • pauliZ x +
    ∑ I : Interval n, ((γ ^ I.len * amplitude ω I : ℝ) : ℂ) • I.place (W I.len)

/-- `gap A`: the minimum distance between two eigenvalues, counted with multiplicity (lines 144-145).
`{a, b} ≤ roots` means that `a` and `b` are two members of the multiset of eigenvalues, so `a = b` needs
multiplicity at least two. For a matrix of size `0` or `1` the set is empty and `gap` is the junk value `0`.
For `H_n` this occurs only for `n = 0`; for its neutral block it occurs for `n = 0` and for every odd `n`, so
bounds on the gap of that block assume `n` even. -/
noncomputable def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sInf {d | ∃ a b : ℂ, ({a, b} : Multiset ℂ) ≤ A.charpoly.roots ∧ d = ‖a - b‖}

/-- `Cov_ψ(A,B) = ⟨ψ, ABψ⟩ - ⟨ψ, Aψ⟩⟨ψ, Bψ⟩` (lines 207-209). -/
def cov {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (A B : Matrix ι ι ℂ) : ℂ :=
  braket ψ ((A * B) *ᵥ ψ) - braket ψ (A *ᵥ ψ) * braket ψ (B *ᵥ ψ)

/-- `ψ` is an orthonormal eigenbasis of `A` (lines 209-210): as many orthonormal vectors as the
dimension, each an eigenvector with a real eigenvalue. -/
structure IsEigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ψ : ι → ι → ℂ) : Prop where
  orthonormal : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0
  eigenvector : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i

/-- `ψ` is an orthonormal eigenbasis of the restriction of `A` to the neutral sector (lines 219-220,
253-255). The vectors are kept in the full space, so `cov` applies to them. -/
structure IsNeutralEigenbasis {n : ℕ} (A : Op n) (ψ : NeutralConfig n → Config n → ℂ) : Prop where
  orthonormal : ∀ i j, braket (ψ i) (ψ j) = if i = j then 1 else 0
  eigenvector : ∀ i, ∃ E : ℝ, A *ᵥ ψ i = (E : ℂ) • ψ i
  neutral : ∀ i σ, magnetization σ ≠ 0 → ψ i σ = 0

/-- `max_ψ |Cov_ψ(A,B)|` over a finite nonempty family of vectors (line 241). -/
noncomputable def maxAbsCov {ι κ : Type*} [Fintype ι] (ψ : κ → ι → ℂ) (A B : Matrix ι ι ℂ) : ℝ :=
  ⨆ i, ‖cov (ψ i) A B‖

/-- `|𝓔|⁻¹ ∑_ψ |Cov_ψ(A,B)|` over a finite nonempty family of vectors (lines 247-248). -/
noncomputable def avgAbsCov {ι κ : Type*} [Fintype ι] [Fintype κ] (ψ : κ → ι → ℂ)
    (A B : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ‖cov (ψ i) A B‖

/-- `J`, (1.3), lines 211-215: `J|+,-⟩ = i|-,+⟩`, `J|-,+⟩ = -i|+,-⟩`, zero on `|+,+⟩`, `|-,-⟩`. -/
noncomputable def opJ : Op 2 :=
  Complex.I • ketbra (ket ![false, true]) (ket ![true, false]) -
    Complex.I • ketbra (ket ![true, false]) (ket ![false, true])

/-- The translate of `J` to the sites with values `x`, `x + 1`; this is `J_{x+1}` of the paper
(lines 217-218). -/
noncomputable def opJAt (n x : ℕ) (h : x + 2 ≤ n) : Op n := placeAt n x h opJ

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

/-- `w_ℓ = exp(-exp((log ℓ)²))` (lines 1775-1778). -/
noncomputable def fastWeight (ℓ : ℕ) : ℝ := Real.exp (-Real.exp (Real.log ℓ ^ 2))

/-- **The fast family** (lines 1770-1778): only words with `m = j²`, `j ≥ 12`, bridge distances
`2^j ≤ r < 2^{j+1}`, and both rules multiplied by `w_ℓ` at lengths `ℓ > 2`. -/
noncomputable def fastW (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => (fastWeight (ℓ + 3) : ℂ) • ∑ j ∈ Finset.Icc 12 (ℓ + 3),
      (wordTerm (j ^ 2) (ℓ + 3) +
        (lam : ℂ) • bridgeTerm (j ^ 2) (Finset.Ico (2 ^ j) (2 ^ (j + 1))) (ℓ + 3))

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

/-- The spectrum of `A` is simple: no eigenvalue is repeated in the multiset of eigenvalues
(line 232). -/
def HasSimpleSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  A.charpoly.roots.Nodup

/-- `U` is a measurable unitary, depending on the disorder, and `U† H_n U` is almost surely diagonal in the
spin basis (lines 159, 363-364, 1007-1038; DHH Theorem 1). -/
structure IsMeasurableDiagonalization (W : Interaction) (γ : ℝ) {n : ℕ} (U : Disorder n → Op n) :
    Prop where
  measurable : Measurable U
  unitary : ∀ ω, U ω ∈ Matrix.unitaryGroup (Config n) ℂ
  isDiag : ∀ᵐ ω ∂disorderMeasure n, ((U ω)ᴴ * hamiltonian W γ ω * U ω).IsDiag

/-- The cover condition (1.8), lines 350-356, which is conclusion (i) of DHH Theorem 1: each `B_I` is an
event of the disorder `h_x`, `x ∈ I`, and `ξ_J`, `J ⊆ I`, and `P(B_I) ≤ γ^{c|I|^α}`. The random set is
`𝓡 = coveredSites B`, for every realization. -/
structure CoverCondition (γ α c : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n)) : Prop where
  measurableSet : ∀ I, MeasurableSet[disorderSigma I.sites] (B I)
  prob_le : ∀ I, (disorderMeasure n).real (B I) ≤ γ ^ (c * (I.len : ℝ) ^ α)

/-- For one realization: `O₁`, `O₂` decompose `U O U†` and `U† O U` over the intervals `J ⊇ S`, the terms are
supported in `J`, and `∑_{J ⊇ S} γ^{-c|(J \ S) \ 𝓡|} max(‖O₁_J‖, ‖O₂_J‖) ≤ C‖O‖` (lines 1057-1120;
DHH (1.6)-(1.7)). Values at `J` not containing `S` are irrelevant. -/
structure IsLocalDecomposition (γ c C : ℝ) {n : ℕ} (R : Finset (Fin n)) (U : Op n) (S : Interval n)
    (O : Op n) (O₁ O₂ : Interval n → Op n) : Prop where
  supported₁ : ∀ J : Interval n, S.sites ⊆ J.sites → SupportedIn J.sites (O₁ J)
  supported₂ : ∀ J : Interval n, S.sites ⊆ J.sites → SupportedIn J.sites (O₂ J)
  sum₁ : U * O * Uᴴ = ∑ J : Interval n with S.sites ⊆ J.sites, O₁ J
  sum₂ : Uᴴ * O * U = ∑ J : Interval n with S.sites ⊆ J.sites, O₂ J
  weighted_le : ∑ J : Interval n with S.sites ⊆ J.sites,
    γ ^ (-(c * (uncovered R (J.sites \ S.sites) : ℝ))) * max ‖O₁ J‖ ‖O₂ J‖ ≤ C * ‖O‖

/-- Conclusion (ii) of DHH Theorem 1, first sentence: almost surely, for every interval `S` and every operator
`O` supported in `S`, both decompositions exist, with the same `𝓡` and `U` (lines 1057-1120). One null set
serves all `S` and `O`. -/
def ConjugationLocality (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∀ᵐ ω ∂disorderMeasure n, ∀ (S : Interval n) (O : Op n), SupportedIn S.sites O →
    ∃ O₁ O₂ : Interval n → Op n, IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O O₁ O₂

/-- Conclusion (ii) of DHH Theorem 1, last sentence: for fixed `O` the terms can be chosen measurably in the
disorder (line 1113). -/
def ConjugationLocalityMeasurable (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∀ (S : Interval n) (O : Op n), SupportedIn S.sites O →
    ∃ O₁ O₂ : Interval n → Disorder n → Op n,
      (∀ J, Measurable (O₁ J)) ∧ (∀ J, Measurable (O₂ J)) ∧
        ∀ᵐ ω ∂disorderMeasure n, IsLocalDecomposition γ c C (coveredSites B ω) (U ω) S O
          (fun J => O₁ J ω) (fun J => O₂ J ω)

open Classical in
/-- Conclusion (iii) of DHH Theorem 1 (lines 1040-1054; DHH (1.8)-(1.9)): almost surely
`U† H_n U = ∑_{x ∉ 𝓡} h_x Z_x + ∑_{J component of 𝓡} D_J + ∑_{I ⊄ 𝓡} E_I`, with measurable, diagonal,
self-adjoint terms supported in `J` and `I`, `‖D_J‖ ≤ C|J|`, and
`sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c|I|} ‖E_I‖ ≤ C`. The two families are indexed by all intervals and used only on
the random index sets. -/
def DiagonalStructure (W : Interaction) (γ c C : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n))
    (U : Disorder n → Op n) : Prop :=
  ∃ D E : Interval n → Disorder n → Op n,
    (∀ J, Measurable (D J)) ∧ (∀ I, Measurable (E I)) ∧
      ∀ᵐ ω ∂disorderMeasure n,
        (U ω)ᴴ * hamiltonian W γ ω * U ω =
            ∑ x : Fin n with x ∉ coveredSites B ω, (field ω x : ℂ) • pauliZ x +
              ∑ J : Interval n with IsComponent (coveredSites B ω) J, D J ω +
              ∑ I : Interval n with ¬I.sites ⊆ coveredSites B ω, E I ω ∧
          (∀ J, IsComponent (coveredSites B ω) J →
            (D J ω).IsDiag ∧ (D J ω).IsHermitian ∧ SupportedIn J.sites (D J ω) ∧
              ‖D J ω‖ ≤ C * J.len) ∧
          (∀ I : Interval n, ¬I.sites ⊆ coveredSites B ω →
            (E I ω).IsDiag ∧ (E I ω).IsHermitian ∧ SupportedIn I.sites (E I ω)) ∧
          ∀ x : Fin n, ∑ I : Interval n with x ∈ I.sites ∧ ¬I.sites ⊆ coveredSites B ω,
            γ ^ (-(c * (I.len : ℝ))) * ‖E I ω‖ ≤ C

/-- All conclusions of DHH Theorem 1 for one chain and given `B` and `U`: the diagonalization and (i), (ii),
(iii), with the same `𝓡`, `U` and `c` throughout (lines 236-238, 927-1120). -/
structure DHHConclusionsFor (W : Interaction) (γ α c C : ℝ) {n : ℕ}
    (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n) : Prop where
  diagonalizes : IsMeasurableDiagonalization W γ U
  cover : CoverCondition γ α c B
  locality : ConjugationLocality γ c C B U
  locality_measurable : ConjugationLocalityMeasurable γ c C B U
  diagonal : DiagonalStructure W γ c C B U

/-- The conclusions of DHH Theorem 1 at coupling `γ` with constants `α`, `c`, `C`: for every `n ≥ 1` there are a
random set `𝓡` and a measurable unitary `U` with (i), (ii), (iii) (lines 236-238). As in DHH, `𝓡` and `U`
may depend on all the parameters. -/
def DHHConclusions (W : Interaction) (γ α c C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
    DHHConclusionsFor W γ α c C B U

open Classical in
/-- Conclusion (iii) of DHH Theorem 1 with the bounds as printed in lines 1040-1054: the decomposition is that of
`DiagonalStructure`, but the bound for the components, `‖D_J‖ ≤ C₁|J|`, and the bound for the weighted sums have
separate constants, and **one** decomposition `D`, `E` serves every exponent `c ∈ s`, with the bound `C₂ c`. For
`s = {c}` and equal constants this is `DiagonalStructure` (`diagonalStructureOn_singleton`). -/
def DiagonalStructureOn (W : Interaction) (γ : ℝ) (s : Set ℝ) (C₁ : ℝ) (C₂ : ℝ → ℝ) {n : ℕ}
    (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n) : Prop :=
  ∃ D E : Interval n → Disorder n → Op n,
    (∀ J, Measurable (D J)) ∧ (∀ I, Measurable (E I)) ∧
      ∀ᵐ ω ∂disorderMeasure n,
        (U ω)ᴴ * hamiltonian W γ ω * U ω =
            ∑ x : Fin n with x ∉ coveredSites B ω, (field ω x : ℂ) • pauliZ x +
              ∑ J : Interval n with IsComponent (coveredSites B ω) J, D J ω +
              ∑ I : Interval n with ¬I.sites ⊆ coveredSites B ω, E I ω ∧
          (∀ J, IsComponent (coveredSites B ω) J →
            (D J ω).IsDiag ∧ (D J ω).IsHermitian ∧ SupportedIn J.sites (D J ω) ∧
              ‖D J ω‖ ≤ C₁ * J.len) ∧
          (∀ I : Interval n, ¬I.sites ⊆ coveredSites B ω →
            (E I ω).IsDiag ∧ (E I ω).IsHermitian ∧ SupportedIn I.sites (E I ω)) ∧
          ∀ c ∈ s, ∀ x : Fin n, ∑ I : Interval n with x ∈ I.sites ∧ ¬I.sites ⊆ coveredSites B ω,
            γ ^ (-(c * (I.len : ℝ))) * ‖E I ω‖ ≤ C₂ c

/-- The events (3.1), lines 937-945: if `|I| = k_m` with `m ≥ 8`, then
`B_I = {gap(D_I⁰) < γ^{k_m/2}}`, `D_I⁰ = diag_s(s·v)` with the `v` of (2.16); for all other lengths
`B_I = ∅`. The random set of Section 3 is `𝓡 = coveredSites (badEvent γ)`. -/
def badEvent (γ : ℝ) {n : ℕ} (I : Interval n) : Set (Disorder n) :=
  {ω | ∃ (m : ℕ) (h : I.len = wordLen m), 8 ≤ m ∧
    gap (diagonal fun s : SignVec m =>
        (signDot s (effField γ ω m I.first (h ▸ I.first_add_len_le)) : ℂ)) <
      γ ^ ((wordLen m : ℝ) / 2)}

/-- `S` and `T` lie on opposite sides of the interval `K`, in either order (lines 238-239). -/
def OppositeSides {n : ℕ} (K : Interval n) (S T : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, x < K.first) ∧ (∀ x ∈ T, K.last < x) ∨ (∀ x ∈ T, x < K.first) ∧ ∀ x ∈ S, K.last < x

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-- The locality hypothesis (1.9), lines 364-370, literally: almost surely, for every `1 ≤ x < n`,
`U† J_x U = ∑_{I ⊇ S_x} A_{x,I}` with `A_{x,I}` supported in `I` and
`∑_{I ⊇ S_x} γ^{-c ℓ_n(I \ S_x)} ‖A_{x,I}‖ ≤ C_n`. The site `x + 1` of the paper has the value `x`; `C_n`
may be random and may take the value `∞`. Only this conjugation and only the translates of `J` occur
(lines 357-359). -/
def TranslateLocality (γ c : ℝ) {n : ℕ} (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
    (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂disorderMeasure n, ∀ (x : ℕ) (h : x + 2 ≤ n),
    let S := (Interval.ofStartLen x 2 two_pos h).sites
    (∀ I : Interval n, S ⊆ I.sites → SupportedIn I.sites (A x I ω)) ∧
      (U ω)ᴴ * opJAt n x h * U ω = ∑ I : Interval n with S ⊆ I.sites, A x I ω ∧
      ENNReal.ofReal (∑ I : Interval n with S ⊆ I.sites,
        γ ^ (-(c * (uncovered (coveredSites B ω) (I.sites \ S) : ℝ))) * ‖A x I ω‖) ≤ Cn ω

/-- `ρ = ∑_{j ≥ 1} j γ^{c j^α}`, (1.11), lines 383-386; the term `j = 0` is zero. -/
noncomputable def coverSeries (γ α c : ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)

/-- The events of lines 397-403, with `u = γ^c`: `{h_x < u}` for `{x}`, `{max(h_x, h_{x+1}) ≥ u}` for `[x,x+1]`,
and empty events for all longer intervals. -/
def sureCoverEvent (u : ℝ) {n : ℕ} (I : Interval n) : Set (Disorder n) :=
  {ω | I.len = 1 ∧ field ω I.first < u ∨
    I.len = 2 ∧ u ≤ max (field ω I.first) (field ω I.last)}

/-- `r = n - 4⌈log₂ n⌉ - 10`, line 1500; used for large `n`, where the difference is a true one. -/
def obstructionDist (n : ℕ) : ℕ := n - 4 * Nat.clog 2 n - 10

/-- `k = 4⌊log₂ r⌋ + 10` for this `r`, line 1501. -/
def obstructionWordLen (n : ℕ) : ℕ := wordLen (Nat.log 2 (obstructionDist n))

/-- The interval `D_n` strictly between `I_L` and `I_R`, with `h` sites deleted at each end: the sites with values
`k + h, …, r - h - 1`. For `h = 0` it is `D_n`, for `h = ⌈A (log n)^{2/α}⌉` it is `Q_n` (lines 1504-1506,
1578-1580). -/
def middleSites (n h : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => obstructionWordLen n + h ≤ x ∧ (x : ℕ) + h < obstructionDist n

/-- `qT/(4m)`, `q = 2^{-12}γ⁸`, `T = γ^{k_m}`: the bound imposed on the `|v_j|` in (2.17) in Section 4
(lines 685-692, 1330). -/
noncomputable def fieldWindow (γ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ 12 * γ ^ 8 * γ ^ wordLen m / (4 * m)

/-- The event `E_n^-` (lines 1653-1654): `ξ_{I_L} ≥ 3/4` and the field restriction on `I_L = [1,k]`. Empty if
`I_L` does not fit in the chain. -/
def leftWordEvent (γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  {ω | ∃ h : 0 + wordLen (Nat.log 2 (obstructionDist n)) ≤ n, 3 / 4 ≤ wordAmplitude ω _ 0 h ∧
    ∀ j, |effField γ ω _ 0 h j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))}

/-- The event `E_n` (lines 1332-1336, 1498-1509): `ξ_{I_L} ∈ [3/4,1]`, `ξ_{I_R} ∈ [1/4,3/8]`, `ξ_F ∈ [1/2,1]` for
the hull `F = [1,r+k]`, and both field restrictions. In Lean this is an event of the disorder, not to be
confused with an eigenbasis. -/
def resonanceEvent (γ : ℝ) (n : ℕ) : Set (Disorder n) :=
  {ω | ∃ (hL : 0 + wordLen (Nat.log 2 (obstructionDist n)) ≤ n)
      (hR : obstructionDist n + wordLen (Nat.log 2 (obstructionDist n)) ≤ n),
    3 / 4 ≤ wordAmplitude ω _ 0 hL ∧
    1 / 4 ≤ wordAmplitude ω _ _ hR ∧ wordAmplitude ω _ _ hR ≤ 3 / 8 ∧
    1 / 2 ≤ amplitude ω (Interval.ofStartLen 0
      (obstructionDist n + wordLen (Nat.log 2 (obstructionDist n))) (by unfold wordLen; omega) (by omega)) ∧
    (∀ j, |effField γ ω _ 0 hL j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))) ∧
    ∀ j, |effField γ ω _ _ hR j| ≤ fieldWindow γ (Nat.log 2 (obstructionDist n))}

/-- The family with the single event `E` attached to the interval `[1,L]`, all others empty (lines 1667-1668). -/
def singleEvent {n : ℕ} (L : ℕ) (E : Set (Disorder n)) (I : Interval n) : Set (Disorder n) :=
  {ω | (I.first : ℕ) = 0 ∧ I.len = L ∧ ω ∈ E}

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Used in the statements below -/

/-- For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}`
fits in the chain (lines 243-246). -/
theorem eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r := by sorry

/-! ## Theorem 1.1, with the random set and the unitary depending on `α` -/

/-- Theorem 1.1, lines 222-255, with the first half of (2) read separately for each `α ∈ (0,1)`: the random
set and the unitary may depend on `α`. Everything else is as in `main_theorem`, from which it is proved. -/
theorem main_theorem_printed :
    ∃ W : ℝ → Interaction,
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        W lam ℓ = ((1 - lam : ℝ) : ℂ) • W 0 ℓ + (lam : ℂ) • W 1 ℓ) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ →
        IsRealSymm (W lam ℓ) ∧ ‖W lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (W lam ℓ)) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → W lam 1 = pauliZ 0 ∧ W lam 2 = pauliZ 0 * pauliZ 1) ∧
      ∃ C : ℝ,
        ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 →
          (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
            (∀ n : ℕ, ∀ᵐ ω ∂disorderMeasure n, HasSimpleSpectrum (hamiltonian (W lam) γ ω)) ∧
            ∀ (a : ℝ) (n : ℕ), 0 < a → 129 ≤ n →
              Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                (disorderMeasure n).real {ω | gap (hamiltonian (W lam) γ ω) < Real.exp (-(a * n))} ∧
              (Even n →
                Real.exp (-(15 * (1 + a + |Real.log γ|) * Real.log n ^ 2)) ≤
                  (disorderMeasure n).real
                    {ω | gap (neutralPart (hamiltonian (W lam) γ ω)) < Real.exp (-(a * n))})) ∧
          (∀ α : ℝ, 0 < α → α < 1 → DHHConclusions (W 0) γ α (1 / 6) C) ∧
          (∀ (n : ℕ) (I : Interval n) (S T : Finset (Fin n)) (A B : Op n),
            OppositeSides I S T →
            SupportedIn S A → SupportedIn T B → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
            (∀ ψ : Disorder n → Config n → Config n → ℂ,
              (∀ ω, IsEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6))) ∧
            (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
              (∀ ω, IsNeutralEigenbasis (hamiltonian (W 0) γ ω) (ψ ω)) →
              AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
              ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
                ENNReal.ofReal (γ ^ ((I.len : ℝ) / 6)))) ∧
          ∀ (r : ℕ) (hr : 256 ≤ r) (lam : ℝ), (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam → lam ≤ 1 →
            ∀ (n y : ℕ) (hy : 9 ≤ y) (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
              (∀ ψ : Disorder n → Config n → Config n → ℂ,
                (∀ ω, IsEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
              (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
                (∀ ω, IsNeutralEigenbasis (hamiltonian (W lam) γ ω) (ψ ω)) →
                AEMeasurable (fun ω => avgAbsCov (ψ ω)
                  (opJAt n y (by have := eight_le_log hr; omega))
                  (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
                ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
                  ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
                    (opJAt n y (by have := eight_le_log hr; omega))
                    (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by sorry

/-! ## Quasi-local diagonalization at `λ = 0` -/

/-- The series `∑_{j ≥ 1} j γ^{(1-c)j}` of line 1053 converges for every `c < 1`, so the infinite sums in
`mainW_quasilocal_diagonalization_sharp` and `fastW_quasilocal_diagonalization_sharp` are genuine sums; the term
`j = 0` is zero. -/
theorem summable_mul_rpow_one_sub {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : c < 1) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) := by sorry

/-- For a single exponent and equal constants, `DiagonalStructureOn` is `DiagonalStructure`. -/
theorem diagonalStructureOn_singleton {W : Interaction} {γ c C : ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} :
    DiagonalStructureOn W γ {c} C (fun _ => C) B U ↔ DiagonalStructure W γ c C B U := by sorry

/-- `DiagonalStructureOn` gives `DiagonalStructure` for each of its exponents, with any constant that is at least as
large as both. -/
theorem DiagonalStructureOn.diagonalStructure {W : Interaction} {γ c C C₁ : ℝ} {C₂ : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    {B : Interval n → Set (Disorder n)} {U : Disorder n → Op n} (h : DiagonalStructureOn W γ s C₁ C₂ B U)
    (hc : c ∈ s) (h₁ : C₁ ≤ C) (h₂ : C₂ c ≤ C) : DiagonalStructure W γ c C B U := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- DHH Theorem 1 (i), last sentence: the events associated with disjoint intervals are independent. Stated as
mutual independence of `B_{I_i}` for any family of pairwise disjoint intervals; two intervals are the special
case of a two-element index type. A consequence of the cover condition (lines 350-356): only its clause that
`B_I` is an event of the disorder in `I` is used. -/
theorem CoverCondition.iIndepSet_of_disjoint {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) {ι : Type*} (I : ι → Interval n)
    (hI : Pairwise fun i j => Disjoint (I i).sites (I j).sites) :
    ProbabilityTheory.iIndepSet (fun i => B (I i)) (disorderMeasure n) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- Assertion (2) of Theorem 1.1, first half, together with the bounds printed in lines 1040-1054. For one
and the same `U` and the `𝓡` of (3.1), at `λ = 0`, `n ≥ 1`, `0 < γ ≤ 1/8`: the conclusions of DHH Theorem 1 hold
with `c = 1/6`, every `α ∈ (0,1)` and `C = 2.001`; and there is one decomposition of `U† H_n U` with
`‖D_B‖ ≤ |B|/(1-γ)` for the components `B` of `𝓡` and, for **every** `0 < c < 1`,
`sup_x ∑_{I ∋ x, I ⊄ 𝓡} γ^{-c|I|} ‖D_I‖ ≤ ∑_{j ≥ 1} j γ^{(1-c)j}`; the series converges by
`summable_mul_rpow_one_sub`. -/
theorem mainW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Disorder n → Op n,
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (mainW 0) γ α (1 / 6) 2.001 (badEvent γ) U) ∧
        DiagonalStructureOn (mainW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) (badEvent γ) U := by sorry

/-- At `λ = 0` the conclusions of DHH Theorem 1, `DHHConclusions`, hold with `c = 1/6` and a numerical `C`, chosen
before `γ`, `α` and `n` (lines 236-238). Proved from `mainW_quasilocal_diagonalization`. -/
theorem mainW_dhhConclusions :
    ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∀ α : ℝ, 0 < α → α < 1 →
      DHHConclusions (mainW 0) γ α (1 / 6) C := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Lines 954-958 ("In fact, summing only over word intervals"): for `0 < γ ≤ 1/8`, every `n` and every site
`x`, `P(x ∈ 𝓡) ≤ ∑_{m≥8} k_m γ^{k_m/3} ≤ ∑_{m≥8} (4m+10) 2^{-4m-10} < 1.1·10⁻¹¹`, with the `𝓡` of (3.1)
and `k_m = 4m+10`. Both series converge, so the `tsum`s are genuine sums. The supremum over `x` is stated as a
bound for every `x`; the middle terms do not depend on `n` or `x`. -/
theorem prob_mem_coveredSites_badEvent {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    Summable (fun m : {m : ℕ // 8 ≤ m} => (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10)) ∧
      (∀ (n : ℕ) (x : Fin n),
        (disorderMeasure n).real {ω | x ∈ coveredSites (badEvent γ) ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3)) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) ≤
        ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) ∧
      ∑' m : {m : ℕ // 8 ≤ m}, (4 * (m : ℝ) + 10) * (2 : ℝ) ^ (-(4 * (m : ℝ)) - 10) <
        1.1 * (10 : ℝ) ^ (-11 : ℤ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal Kronecker

/-! ## Proposition 1.2: the obstruction at `λ > 0` -/

/-- `ℓ_n(S)` is integrable under the cover condition, so its expectation is a genuine one (lines 353-357,
374). -/
theorem integrable_uncovered {γ α c : ℝ} {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) (S : Finset (Fin n)) :
    Integrable (fun ω => (uncovered (coveredSites B ω) S : ℝ)) (disorderMeasure n) := by sorry

/-- The logarithmic form of a lower bound in `[0,∞]`, with `log ∞ = ∞` (line 373). -/
theorem ofReal_exp_le_iff_le_log (a : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp a) ≤ x ↔ (a : EReal) ≤ ENNReal.log x := by sorry

/-- **Proposition 1.2**, lines 361-377. For fixed `0 < λ ≤ 1`, `0 < γ ≤ 1/8`, `c > 0`,
`0 < α < 1` and `0 < p ≤ ∞` there is `K`, depending on nothing else, such that for every `n ≥ 2` and all data
satisfying (1.8) and (1.9)
`‖C_n‖_{L^p} ≥ exp[(c|log γ|/2) E ℓ_n([1,n]) - K (log n)^{2/α}]` in `[0,∞]`. By
`ofReal_exp_le_iff_le_log` this is (1.10), `log ‖C_n‖_{L^p} ≥ …`, with `log ∞ = ∞`. Neither `C_n`
nor the `A_{x,I}` are assumed measurable; for a `C_n` that is not a.e. measurable Mathlib's norm is `∞`, and the
bound is trivial. -/
theorem mainW_obstruction {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
            ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
              K * Real.log n ^ (2 / α))) ≤
          eLpNorm Cn p (disorderMeasure n) := by sorry

/-- The hypotheses of Proposition 1.2 can be met for every `n`, `c`, `α`, with a finite `C_n`: no events, a
measurable diagonalization, and only the full interval in (1.9). The two assumptions on `W` (self-adjoint matrices,
almost surely simple spectrum) hold for `mainW` and `fastW`. -/
theorem exists_obstruction_data {W : Interaction} (hW : ∀ ℓ, (W ℓ).IsHermitian) {γ c α : ℝ}
    (hγ : 0 < γ) {n : ℕ} (hs : ∀ᵐ ω ∂disorderMeasure n, (hamiltonian W γ ω).charpoly.roots.Nodup) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
      (A : ℕ → Interval n → Disorder n → Op n) (C : ℝ),
      CoverCondition γ α c B ∧ IsMeasurableDiagonalization W γ U ∧
        TranslateLocality γ c B U A fun _ => ENNReal.ofReal C := by sorry

/-! ## Consequences -/

/-- (1.11), lines 381-386: the series converges and `P(x ∈ 𝓡_n) ≤ ρ` for every site. -/
theorem prob_covered_le {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α) :
    Summable (fun j : ℕ => (j : ℝ) * γ ^ (c * (j : ℝ) ^ α)) ∧
      ∀ (n : ℕ) (B : Interval n → Set (Disorder n)), CoverCondition γ α c B → ∀ x : Fin n,
        (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤ coverSeries γ α c := by sorry

/-- For fixed `c`, `α`, `ρ → 0` as `γ ↓ 0` (lines 387-388). -/
theorem tendsto_coverSeries {α c : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun γ => coverSeries γ α c) (𝓝[>] 0) (𝓝 0) := by sorry

/-- If `ρ < 1`, `ρ` as in (1.11), then `E ℓ_n([1,n]) ≥ (1-ρ) n` (lines 388-389). -/
theorem mean_uncovered_ge {γ α c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hα : 0 < α)
    (hρ : coverSeries γ α c < 1) {n : ℕ} {B : Interval n → Set (Disorder n)}
    (hB : CoverCondition γ α c B) :
    (1 - coverSeries γ α c) * n ≤
      ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n := by sorry

/-- Lines 389-390: if `ρ < 1`, `ρ` as in (1.11), every fixed positive moment of `C_n` grows at least exponentially:
for every rate `κ < p c |log γ| (1-ρ)/2`, which may be positive, `E C_n^p ≥ e^{κn}` for all large `n`, uniformly in
the data. -/
theorem mainW_moments_grow {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : coverSeries γ α c < 1) {p κ : ℝ} (hp : 0 < p)
    (hκ : κ < p * c * |Real.log γ| * (1 - coverSeries γ α c) / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (κ * n)) ≤ ∫⁻ ω, Cn ω ^ p ∂disorderMeasure n := by sorry

/-- What the proof gives at one fixed `γ` with `ρ < 1`, `ρ` as in (1.11): for every constant `C`, (1.8) and
conclusion (ii) of DHH Theorem 1 with constant `C` are impossible for all large `n` (lines 389-394). -/
theorem mainW_no_uniform_locality {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : coverSeries γ α c < 1) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
        ConjugationLocality γ c C B U := by sorry

/-- Lines 390-394: for fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which conclusions
(i) and (ii) of DHH Theorem 1 hold for all `n ≥ 1` and all `0 < γ < γ₀`. The clause of (ii) on measurable
choices is not used, which makes the statement stronger. -/
theorem mainW_not_dhh {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ, 0 < γ → γ < γ₀ →
        ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
          IsMeasurableDiagonalization (mainW lam) γ U ∧ CoverCondition γ α c B ∧
            ConjugationLocality γ c C B U := by sorry

/-- For fixed `λ ∈ (0,1]` there are no `c > 0`, `α ∈ (0,1)`, `C`, `γ₀ > 0` for which all conclusions of DHH Theorem 1,
`DHHConclusions`, hold for all `0 < γ < γ₀` (lines 390-394). This follows from `mainW_not_dhh`, which needs only
conclusions (i) and (ii). -/
theorem mainW_not_dhhConclusions {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ¬ ∃ c α C γ₀ : ℝ, 0 < c ∧ 0 < α ∧ α < 1 ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → DHHConclusions (mainW lam) γ α c C := by sorry

/-! ## A random set that is the whole chain -/

/-- Lines 396-405: if `n ≥ 2` and `u = γ^c ≥ 2^{-1/2}`, the events `sureCoverEvent u` satisfy (1.8) for every
`α ∈ (0,1)`, and the random set is the whole chain, `𝓡_n = [1,n]`, for every realization. -/
theorem sureCover {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c) {n : ℕ}
    (hn : 2 ≤ n) :
    (∀ α : ℝ, 0 < α → α < 1 → CoverCondition γ α c (sureCoverEvent (n := n) (γ ^ c))) ∧
      ∀ ω : Disorder n, coveredSites (sureCoverEvent (γ ^ c)) ω = Finset.univ := by sorry

/-- Lines 404-406: if `n ≥ 2` and `γ^c ≥ 2^{-1/2}`, then with the events `sureCoverEvent` the locality hypothesis
(1.9) holds with `C_n = 1`, using only the full interval, for every unitary `U`, in particular for every
diagonalization. For both conjugations of arbitrary observables the locality estimate also holds with constant `1`,
with measurable terms if `U` is measurable. -/
theorem sureCover_locality {γ c : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) (hu : (√2)⁻¹ ≤ γ ^ c)
    {n : ℕ} (hn : 2 ≤ n) (U : Disorder n → Op n)
    (hU : ∀ ω, U ω ∈ Matrix.unitaryGroup (Config n) ℂ) :
    (∃ A : ℕ → Interval n → Disorder n → Op n, (∀ x I ω, I.len ≠ n → A x I ω = 0) ∧
      TranslateLocality γ c (sureCoverEvent (γ ^ c)) U A fun _ => 1) ∧
    ConjugationLocality γ c 1 (sureCoverEvent (γ ^ c)) U ∧
    (Measurable U → ConjugationLocalityMeasurable γ c 1 (sureCoverEvent (γ ^ c)) U) := by sorry

/-- Lines 406-407: the full diagonal Hamiltonian has norm at most `n/(1-γ)`, for every realization, every
`λ ∈ [0,1]` and every unitary `U`. -/
theorem norm_conjugated_hamiltonian_le {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ < 1) {n : ℕ} (ω : Disorder n) {U : Op n} (hU : U ∈ Matrix.unitaryGroup (Config n) ℂ) :
    ‖Uᴴ * hamiltonian (mainW lam) γ ω * U‖ ≤ n / (1 - γ) := by sorry

/-! ## Bounded constants, and Remark 4.1 -/

/-- With `x = 10` the two words fit: `I_L` starts at the first site and `I_R` ends at `r + k ≤ n`
(lines 1503-1504). -/
theorem obstructionDist_add_le {n : ℕ} (h : 0 < obstructionDist n) :
    obstructionDist n + obstructionWordLen n ≤ n := by sorry

/-- Lines 1638-1642: if `C_n ≤ C` almost surely, then for `n ≥ n₀`, with `n₀` not depending on `C` or on the
data, `P(ℓ_n(Q_n) > 2 log(2C)/(c|log γ|)) ≤ e^{-(log n)²}`. Here `A` is any constant with
`c|log γ|A^α ≥ b + 3`, `b = 27(1+|log γ|)` (lines 1510-1512, 1596), and `Q_n` is formed with it. -/
theorem mainW_bounded_constant {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {a : ℝ} (ha : 0 < a) (hb : 27 * (1 + |Real.log γ|) + 3 ≤ c * |Real.log γ| * a ^ α) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (mainW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ∀ C : ℝ, (∀ᵐ ω ∂disorderMeasure n, Cn ω ≤ ENNReal.ofReal C) →
          (disorderMeasure n).real {ω | 2 * Real.log (2 * C) / (c * |Real.log γ|) <
            (uncovered (coveredSites B ω) (middleSites n ⌈a * Real.log n ^ (2 / α)⌉₊) : ℝ)} ≤
              Real.exp (-Real.log n ^ 2) := by sorry

/-- Remark 4.1, lines 1651-1672. There is `b₀ > 0`, depending on `γ` only, with
`P(E_n^-) ≤ (qT/(2m))^m ≤ e^{-b₀(log n)²}` for large `n`. If `0 < c|log γ|a^α < b₀` and `L = ⌊a(log n)^{2/α}⌋`,
then for large `n`: `k < L < r`, `E_n ⊆ E_n^-`, the single event `B_[1,L] = E_n^-` satisfies (1.8),
`E|𝓡_n| = L P(E_n^-)`, `P(E_n) > 0` and `E[|D_n ∩ 𝓡_n| | E_n] = L - k`. Moreover `E|𝓡_n| → 0`, while `L - k` is of
order `(log n)^{2/α}`. The optimality question at 1673-1675 is not a claim. -/
theorem conditioning_remark {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ b₀ : ℝ, 0 < b₀ ∧
      (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (disorderMeasure n).real (leftWordEvent γ n) ≤
            (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) ∧
          (2 * fieldWindow γ (Nat.log 2 (obstructionDist n))) ^ Nat.log 2 (obstructionDist n) ≤
            Real.exp (-(b₀ * Real.log n ^ 2))) ∧
      ∀ c α a : ℝ, 0 < c → 0 < α → α < 1 → 0 < a → c * |Real.log γ| * a ^ α < b₀ →
        (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          let L := ⌊a * Real.log n ^ (2 / α)⌋₊
          let B : Interval n → Set (Disorder n) := singleEvent L (leftWordEvent γ n)
          obstructionWordLen n < L ∧ L < obstructionDist n ∧
            resonanceEvent γ n ⊆ leftWordEvent γ n ∧ CoverCondition γ α c B ∧
            ∫ ω, ((coveredSites B ω).card : ℝ) ∂disorderMeasure n =
              L * (disorderMeasure n).real (leftWordEvent γ n) ∧
            0 < (disorderMeasure n).real (resonanceEvent γ n) ∧
            ∫ ω, ((middleSites n 0 ∩ coveredSites B ω).card : ℝ)
                ∂ProbabilityTheory.cond (disorderMeasure n) (resonanceEvent γ n) =
              (L : ℝ) - obstructionWordLen n) ∧
        Tendsto (fun n : ℕ => (⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) *
          (disorderMeasure n).real (leftWordEvent γ n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => ((⌊a * Real.log n ^ (2 / α)⌋₊ : ℝ) - obstructionWordLen n) /
          Real.log n ^ (2 / α)) atTop (𝓝 a) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-! ## The obstruction for the interactions with faster decay -/

/-- Proposition 1.2 for the fast family (lines 1823-1834): the hypotheses are those of
`mainW_obstruction` with the other Hamiltonian, the leading term is the same, and the error is
`O(exp((5/α)(log log n)²))`. -/
theorem fastW_obstruction {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {γ c α : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n)
        (A : ℕ → Interval n → Disorder n → Op n) (Cn : Disorder n → ℝ≥0∞),
        CoverCondition γ α c B → IsMeasurableDiagonalization (fastW lam) γ U →
          TranslateLocality γ c B U A Cn →
        ENNReal.ofReal (Real.exp (c * |Real.log γ| / 2 *
            ∫ ω, (uncovered (coveredSites B ω) Finset.univ : ℝ) ∂disorderMeasure n -
              K * Real.exp (5 / α * Real.log (Real.log n) ^ 2))) ≤
          eLpNorm Cn p (disorderMeasure n) := by sorry

/-- The error term is `o(n)` (lines 1832-1834). -/
theorem fastW_obstruction_error {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => Real.exp (5 / α * Real.log (Real.log n) ^ 2) / n) atTop (𝓝 0) := by sorry

end SpinCorrelations

end
