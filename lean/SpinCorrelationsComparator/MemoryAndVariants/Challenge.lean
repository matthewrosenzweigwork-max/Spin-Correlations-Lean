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
# Spin memory, transport, and other interactions

Statements from M. Rosenzweig, *Limited level attraction and eigenstate correlations in random spin chains*, Hexagon
2612.11597v1. The results of Section 5: local spin memory, magnetization transfer, a variant that
agrees at short lengths, and interactions with faster decay. The definition `Interval.ofStartLen` is not used in this
file. It is included so that Lean gives the same names to automatic helper proofs as in the library.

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

/-- `M_b = ∑_{x ≤ b} Z_x`, the first `b` sites (line 1686). -/
def leftZ (n b : ℕ) : Op n := ∑ x : Fin n with x.val < b, pauliZ x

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

/-- The variant that agrees up to length `R` (lines 1746-1750): the interactions at different `λ` agree on
intervals of length at most `R`, because the bridge term is omitted at those lengths. All words and all
longer bridges are kept, so the range is still unbounded; this is not a finite-range model. -/
noncomputable def agreeW (R : ℕ) (lam : ℝ) : Interaction
  | 0 => 0
  | 1 => pauliZ 0
  | 2 => pauliZ 0 * pauliZ 1
  | ℓ + 3 => ∑ m ∈ Finset.Icc 8 (ℓ + 3),
      (wordTerm m (ℓ + 3) +
        (lam : ℂ) • if ℓ + 3 ≤ R then 0 else bridgeTerm m (bridgeDist m) (ℓ + 3))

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

/-- `S` and `T` lie on opposite sides of the interval `K`, in either order (lines 238-239). -/
def OppositeSides {n : ℕ} (K : Interval n) (S T : Finset (Fin n)) : Prop :=
  (∀ x ∈ S, x < K.first) ∧ (∀ x ∈ T, K.last < x) ∨ (∀ x ∈ T, x < K.first) ∧ ∀ x ∈ S, K.last < x

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The set `𝒫` of pairs `x < y` that are consecutive in `S_A ∪ S_B` and belong to different supports
(lines 1166-1167). -/
def consecutivePairs {n : ℕ} (S T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ (p.1 ∈ S ∧ p.2 ∈ T ∨ p.1 ∈ T ∧ p.2 ∈ S) ∧ ∀ z ∈ S ∪ T, ¬(p.1 < z ∧ z < p.2)

/-- The number of up spins to the right of the cut between the `b`-th and the next site,
`N_R = ∑_{x > b} (1 + Z_x)/2` (lines 1727-1730). -/
noncomputable def rightCharge (n b : ℕ) : Op n :=
  ∑ x : Fin n with b ≤ x.val, (1 / 2 : ℂ) • (1 + pauliZ x)

/-- The maximal net charge transfer across the cut,
`sup_{t, ψ₀} |⟨ψ₀, (N_R(t) - N_R(0)) ψ₀⟩|` over real times and unit vectors, as a value in `[0,∞]`
(lines 1727-1730, citing (3) of Jiang, Surace and Motrunich). -/
noncomputable def maxChargeTransfer {n : ℕ} (H : Op n) (b : ℕ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (ψ : {ψ : Config n → ℂ // braket ψ ψ = 1}),
    ENNReal.ofReal ‖braket ψ.1 ((heisenberg H t (rightCharge n b) - rightCharge n b) *ᵥ ψ.1)‖

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Used in the statements below -/

/-- For `r ≥ 256` the word index `m = ⌊log₂ r⌋` of assertion (3) is at least `8`, so `k ≥ 42` and `J_{x+r}`
fits in the chain (lines 243-246). -/
theorem eight_le_log {r : ℕ} (hr : 256 ≤ r) : 8 ≤ Nat.log 2 r := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- `⌊log₂ r⌋² ≥ 1` in the range where the fast family has bridges; typing helper for `J_{x+r}`
(lines 1767, 1771-1773). -/
theorem one_le_log_sq {r : ℕ} (hr : 4096 ≤ r) : 1 ≤ Nat.log 2 r ^ 2 := by sorry

/-! ## Spin memory and transport -/

/-- (5.1), lines 1684-1691: for every realization of the disorder, every real `t` and every site `x`,
`2^{-n} tr(τ_t(Z_x) Z_x) ≥ 1 - 2 ∑_{m ≥ 8} k_m 2^{m - k_m}`. The trace is real and the series converges.
No bound on `γ` is needed. -/
theorem mainW_memory {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    (x : Fin n) :
    Summable (fun m : {m : ℕ // 8 ≤ m} =>
        (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ))) ∧
      (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
          (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ *
          (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by sorry

/-- The right-hand side of (5.1) is positive; its value is `1 - 5.7·10⁻⁹` up to rounding. It depends on neither
`n`, `t`, `x`, `γ`, `λ` nor the disorder. This is what "persists" (lines 81, 196, 314-315) needs beyond
(5.1). -/
theorem memory_bound_pos :
    0 < 1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
      (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) := by sorry

/-- Lines 81, 196, 314-315: in both examples, `λ = 0` and `λ > 0`, local spin memory persists for all time.
One constant `c > 0` bounds `2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all
real `t` and all sites `x`. Proved from `mainW_memory` and `memory_bound_pos`. -/
theorem mainW_memory_persists : ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∀ (γ : ℝ) (n : ℕ) (ω : Disorder n) (t : ℝ) (x : Fin n),
      c ≤ ((2 : ℝ) ^ n)⁻¹ *
        (trace (heisenberg (hamiltonian (mainW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by sorry

/-- (5.2), lines 1684-1691: for every realization, every real `t` and `1 ≤ b < n`,
`‖τ_t(M_b) - M_b‖ ≤ 2`. No bound on `γ` is needed. -/
theorem mainW_cut {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    ‖heisenberg (hamiltonian (mainW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by sorry

/-- Lines 1727-1730: the maximal net charge transfer across any cut is at most one, for every realization;
equivalently `‖N_R(t) - N_R(0)‖ ≤ 1` for all `t`. -/
theorem mainW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (mainW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (mainW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## A variant that does not depend on `λ` up to a given length -/

/-- The matrices `W_ℓ(λ)` of the variant that agrees up to length `R` are real symmetric contractions preserving the
magnetization (lines 1746-1750). -/
theorem agreeW_wellFormed (R : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (agreeW R lam ℓ) ∧ ‖agreeW R lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (agreeW R lam ℓ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The variant keeps the properties of the family listed in the theorem (lines 223-228, 1746-1750): affine in
`λ`, real symmetric magnetization-preserving contractions, `Z` and `Z ⊗ Z` at lengths one and two; at
`λ = 0` it is `W(0)`. -/
theorem agreeW_family (R : ℕ) :
    (∀ (lam : ℝ) (ℓ : ℕ),
      agreeW R lam ℓ = ((1 - lam : ℝ) : ℂ) • agreeW R 0 ℓ + (lam : ℂ) • agreeW R 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (agreeW R lam ℓ) ∧
      ‖agreeW R lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (agreeW R lam ℓ)) ∧
    (∀ lam : ℝ, agreeW R lam 1 = pauliZ 0 ∧ agreeW R lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ ℓ : ℕ, agreeW R 0 ℓ = mainW 0 ℓ := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- For the variant that agrees up to length `R`, the interaction at lengths at most `R` does not depend on `λ`:
it is the interaction at `λ = 0` (lines 1746-1750). -/
theorem agreeW_eq_of_le {R ℓ : ℕ} (h : ℓ ≤ R) (lam : ℝ) : agreeW R lam ℓ = mainW 0 ℓ := by sorry

/-- Beyond length `R`, the variant that agrees up to length `R` is the main family (lines 1746-1750). -/
theorem agreeW_eq_of_lt {R ℓ : ℕ} (h : R < ℓ) (lam : ℝ) : agreeW R lam ℓ = mainW lam ℓ := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- Lines 1746-1750: for the variant with parameter `R`, the interactions at any two values of `λ`, in
particular at `λ = 0` and at `λ > 0`, coincide on every interval of length at most `R`, in every chain. -/
theorem agreeW_place_eq (R : ℕ) {n : ℕ} (I : Interval n) (hI : I.len ≤ R) (lam lam' : ℝ) :
    I.place (agreeW R lam I.len) = I.place (agreeW R lam' I.len) := by sorry

/-- Lines 1748-1750: (1.6), with the same constant `27`, holds for the variant as soon as `k + r > R`,
`k = 4⌊log₂ r⌋ + 10`; also in the neutral sector. Here `y = x - 1` is the value of the site `x`, and
`[x-9, x+r+k-10] ⊆ [1,n]`. -/
theorem agreeW_correlation (R : ℕ) {lam γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {r : ℕ} (hr : 256 ≤ r)
    (hlam : (2 : ℝ) ^ (14 - 3 * (r : ℤ)) ≤ lam) (h1 : lam ≤ 1)
    (hR : R < 4 * Nat.log 2 r + 10 + r) {n y : ℕ} (hy : 9 ≤ y)
    (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9) :
    (∀ ψ : Disorder n → Config n → Config n → ℂ,
      (∀ ω, IsEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) ∧
    (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
      (∀ ω, IsNeutralEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
          (opJAt n (y + r) (by have := eight_le_log hr; omega))) (disorderMeasure n) ∧
        ENNReal.ofReal (Real.exp (-(27 * (1 + |Real.log γ|) * Real.log r ^ 2))) ≤
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := eight_le_log hr; omega))
            (opJAt n (y + r) (by have := eight_le_log hr; omega))) ∂disorderMeasure n) := by sorry

/-- For the variant that agrees up to length `R` and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every
stretched exponential `C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋ + 10`, and all choices of eigenbases (lines 270-277, 1746-1750). -/
theorem agreeW_exceeds_stretched (R : ℕ) {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 256 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (agreeW R lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := eight_le_log (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := eight_le_log (hr₀.trans hr'); omega))) ∂disorderMeasure n := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Interactions with faster decay -/

/-- The two ends of a bridge are disjoint in the fast family: `k_{j²} ≤ 2^j` for `j ≥ 12`
(lines 1771-1773). -/
theorem wordLen_sq_le_two_pow {j : ℕ} (hj : 12 ≤ j) : wordLen (j ^ 2) ≤ 2 ^ j := by sorry

/-- In the fast family the sets of bridge lengths are disjoint as `j` varies (lines 1772-1774). -/
theorem fastDist_unique {j j' r r' : ℕ} (hr : r ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hr' : r' ∈ Finset.Ico (2 ^ j') (2 ^ (j' + 1)))
    (h : wordLen (j ^ 2) + r = wordLen (j' ^ 2) + r') : j = j' := by sorry

/-- The matrices `W_ℓ(λ)` of the fast family are real symmetric contractions preserving the magnetization (lines
1770-1778). -/
theorem fastW_wellFormed {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ℓ : ℕ) :
    IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧ PreservesMagnetization (fastW lam ℓ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The fast family has the properties listed in the theorem (lines 223-228), and its range is unbounded: for
every `λ ∈ [0,1]` there are nonzero terms at arbitrarily large lengths (lines 455-457, 1839-1840). -/
theorem fastW_family :
    (∀ (lam : ℝ) (ℓ : ℕ),
      fastW lam ℓ = ((1 - lam : ℝ) : ℂ) • fastW 0 ℓ + (lam : ℂ) • fastW 1 ℓ) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ ℓ : ℕ, IsRealSymm (fastW lam ℓ) ∧ ‖fastW lam ℓ‖ ≤ 1 ∧
      PreservesMagnetization (fastW lam ℓ)) ∧
    (∀ lam : ℝ, fastW lam 1 = pauliZ 0 ∧ fastW lam 2 = pauliZ 0 * pauliZ 1) ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧ fastW lam ℓ ≠ 0 := by sorry

/-- Lines 1752-1758: one family, not depending on `p`, with
`e^{ℓ^p} sup_{λ ∈ [0,1]} ‖W_ℓ(λ)‖ → 0` as `ℓ → ∞` for every `p > 0`. The norms are bounded, so the supremum is a
genuine one. -/
theorem fastW_decay :
    (∀ ℓ : ℕ, BddAbove (Set.range fun lam : unitInterval => ‖fastW lam ℓ‖)) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun ℓ : ℕ => Real.exp ((ℓ : ℝ) ^ p) * ⨆ lam : unitInterval, ‖fastW lam ℓ‖)
          atTop (𝓝 0) := by sorry

/-- The fast family has unbounded range: for every `λ ∈ [0,1]` and every `N` there is a length `ℓ > N` such
that `W_ℓ(λ)` acts on all of its `ℓ` sites, i.e. is not supported in any smaller set; in particular it is not
zero (lines 1839-1840). -/
theorem fastW_unbounded_range {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∃ ℓ : ℕ, N < ℓ ∧ ∀ S : Finset (Fin ℓ), SupportedIn S (fastW lam ℓ) → S = Finset.univ := by sorry

/-! ## Faster decay: spectrum and correlations -/

/-- For the fast family and each fixed `λ ∈ [0,1]` the spectrum is almost surely simple (lines 230-232, 705-717,
1759-1764). -/
theorem fastW_ae_simple {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) (n : ℕ) :
    ∀ᵐ ω ∂disorderMeasure n, (hamiltonian (fastW lam) γ ω).charpoly.roots.Nodup := by sorry

/-- Spacing bound for the fast family (lines 1759-1764, 1779-1783, 1812-1821): for every `C > 4`, `a > 0` and
`γ ≤ 1/8` there is `n₀`, not depending on `λ`, such that for `n ≥ n₀`
`P(g_n < e^{-an}) ≥ exp[-exp(C (log log n)²)]`; also in the neutral sector for `n` even. -/
theorem fastW_small_gap {C a γ : ℝ} (hC : 4 < C) (ha : 0 < a) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ∧
        (Even n → Real.exp (-Real.exp (C * Real.log (Real.log n) ^ 2)) ≤
          (disorderMeasure n).real
            {ω | gap (neutralPart (hamiltonian (fastW lam) γ ω)) < Real.exp (-(a * n))}) := by sorry

/-- For the fast family no stretched exponential upper bound holds for the probability of a small spacing
(lines 1765-1766), for any `λ ∈ [0,1]`; in particular the displayed bound (1.2) fails, and with it full
limited level attraction. Nothing is claimed about weaker forms of (1.2). -/
theorem fastW_no_stretched_spacing {lam γ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    (∀ a : ℝ, 0 < a → ¬ ∃ C' c' α : ℝ, 0 < c' ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < Real.exp (-(a * n))} ≤
        C' * Real.exp (-(c' * (n : ℝ) ^ α))) ∧
    (¬ ∃ C₀ ν : ℝ, 0 < ν ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (disorderMeasure n).real {ω | gap (hamiltonian (fastW lam) γ ω) < ε} ≤ C₀ ^ n * ε ^ ν) ∧
    ¬ LLA (fastW lam) γ := by sorry

/-- Correlation bound for the fast family (lines 1759-1767, 1785-1821): for every `C > 4`, `λ ∈ (0,1]` and
`γ ≤ 1/8` there is `r₀` such that for all `r ≥ r₀`, with `k = 4⌊log₂ r⌋² + 10`, and all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, the expected average is at least `exp[-exp(C (log log r)²)]`; also in the neutral
sector. `4096 ≤ r₀` only makes the positions well typed. -/
theorem fastW_correlation {C lam γ : ℝ} (hC : 4 < C) (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ)
    (hγ8 : γ ≤ 1 / 8) :
    ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
      (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
      (∀ ψ : Disorder n → Config n → Config n → ℂ,
        (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) ∧
      (Even n → ∀ ψ : Disorder n → NeutralConfig n → Config n → ℂ,
        (∀ ω, IsNeutralEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
          AEMeasurable (fun ω => avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) (disorderMeasure n) ∧
          ENNReal.ofReal (Real.exp (-Real.exp (C * Real.log (Real.log r) ^ 2))) ≤
            ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω) (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
              (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n) := by sorry

/-- For the fast family and fixed `λ ∈ (0,1]`, the average over the eigenstates exceeds every stretched exponential
`C' exp(-c' r^α)`, `α > 0`, at all sufficiently large distances `r`, for all `n`, `x` with
`[x-9, x+r+k-10] ⊆ [1,n]`, `k = 4⌊log₂ r⌋² + 10`, and all choices of eigenbases (lines 1759-1767). -/
theorem fastW_exceeds_stretched {lam γ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ C' c' α : ℝ, 0 < C' → 0 < c' → 0 < α →
      ∃ (r₀ : ℕ) (hr₀ : 4096 ≤ r₀), ∀ (r : ℕ) (hr' : r₀ ≤ r) (n y : ℕ) (hy : 9 ≤ y)
        (hfit : y + r + (4 * Nat.log 2 r ^ 2 + 10) ≤ n + 9),
        ∀ ψ : Disorder n → Config n → Config n → ℂ, (∀ ω, IsEigenbasis (hamiltonian (fastW lam) γ ω) (ψ ω)) →
        ENNReal.ofReal (C' * Real.exp (-(c' * (r : ℝ) ^ α))) <
          ∫⁻ ω, ENNReal.ofReal (avgAbsCov (ψ ω)
            (opJAt n y (by have := one_le_log_sq (hr₀.trans hr'); omega))
            (opJAt n (y + r) (by have := one_le_log_sq (hr₀.trans hr'); omega))) ∂disorderMeasure n := by sorry

/-- `exp(C (log log s)²) = o(s^α)` for all `C, α > 0` (lines 1765-1766). -/
theorem tendsto_exp_loglog_sq_div_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun s : ℝ => Real.exp (C * Real.log (Real.log s) ^ 2) / s ^ α) atTop (𝓝 0) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Faster decay: the upper bounds at `λ = 0` -/

/-- Lines 1836-1838 ("All upper bounds in Section 3 persist"), for the part of Section 3 up to line 1120: for the
fast family at `λ = 0` one random set `𝓡 = coveredSites B` and one `U` satisfy the conclusions of DHH Theorem 1 with
the same constants, the bounds of lines 1040-1054 as in `mainW_quasilocal_diagonalization_sharp`, and the first
bound of lines 954-958, `P(x ∈ 𝓡) ≤ ∑_{m ≥ 8} k_m γ^{k_m/3}` for every site `x`. The number `1.1·10⁻¹¹` follows in
`fastW_quasilocal_diagonalization_cover`. -/
theorem fastW_quasilocal_diagonalization_sharp {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        DiagonalStructureOn (fastW 0) γ (Set.Ioo 0 1) (1 - γ)⁻¹
          (fun c => ∑' j : ℕ, (j : ℝ) * γ ^ ((1 - c) * (j : ℝ))) B U ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} ≤
          ∑' m : {m : ℕ // 8 ≤ m}, (wordLen m : ℝ) * γ ^ ((wordLen m : ℝ) / 3) := by sorry

/-- The conclusions of DHH Theorem 1 for the fast family at `λ = 0`, with the same constants; one `𝓡` and one
`U` serve all `α` (lines 236-238, 1836-1838). Proved from `fastW_quasilocal_diagonalization_sharp`. -/
theorem fastW_quasilocal_diagonalization {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      ∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory

/-- Lines 954-958 with 1836-1838: for the fast family at `λ = 0` the random set of the diagonalization covers a given
site with probability less than `1.1·10⁻¹¹`. Proved from `fastW_quasilocal_diagonalization_sharp` and the numerical
part of `prob_mem_coveredSites_badEvent`. -/
theorem fastW_quasilocal_diagonalization_cover {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (B : Interval n → Set (Disorder n)) (U : Disorder n → Op n),
      (∀ α : ℝ, 0 < α → α < 1 → DHHConclusionsFor (fastW 0) γ α (1 / 6) 2.001 B U) ∧
        ∀ x : Fin n, (disorderMeasure n).real {ω | x ∈ coveredSites B ω} < 1.1 * (10 : ℝ) ^ (-11 : ℤ) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The bound (1.5) for the fast family at `λ = 0`, with `C = 1` and `c = 1/6`: for contractions `A`, `B` supported
on opposite sides of an interval of `d ≥ 1` sites, `E max_ψ |Cov_ψ(A,B)| ≤ γ^{d/6}` (lines 238-242, 1836-1838). -/
theorem fastW_cov_decay {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (K : Interval n)
    {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by sorry

/-- The bound of `fastW_cov_decay` in the sector of zero magnetization, `n` even (lines 238-242, 251-255, 1836-1838). -/
theorem fastW_cov_decay_neutral {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (heven : Even n)
    (K : Interval n) {S T : Finset (Fin n)} (hST : OppositeSides K S T) {A B : Op n}
    (hA : SupportedIn S A) (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → NeutralConfig n → Config n → ℂ)
    (hψ : ∀ ω, IsNeutralEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (γ ^ ((K.len : ℝ) / 6)) := by sorry

end SpinCorrelations

namespace SpinCorrelations

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

/-- The bound (3.26) for the fast family at `λ = 0`: for contractions `A`, `B` with disjoint supports in
any position, `E max_ψ |Cov_ψ(A,B)| ≤ ∑_{(x,y) ∈ 𝒫} γ^{(y-x)/6}` (lines 1164-1177, 1836-1838). -/
theorem fastW_interleaved_upper {γ : ℝ} (hγ : 0 < γ) (hγ8 : γ ≤ 1 / 8) {n : ℕ} (hn : 1 ≤ n)
    {S T : Finset (Fin n)} (hST : Disjoint S T) {A B : Op n} (hA : SupportedIn S A)
    (hB : SupportedIn T B) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    (ψ : Disorder n → Config n → Config n → ℂ)
    (hψ : ∀ ω, IsEigenbasis (hamiltonian (fastW 0) γ ω) (ψ ω)) :
    AEMeasurable (fun ω => maxAbsCov (ψ ω) A B) (disorderMeasure n) ∧
      ∫⁻ ω, ENNReal.ofReal (maxAbsCov (ψ ω) A B) ∂disorderMeasure n ≤
        ENNReal.ofReal (∑ p ∈ consecutivePairs S T, γ ^ ((((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) / 6)) := by sorry

/-! ## Faster decay: memory and transport -/

/-- The bound (5.1) for the fast family, with the same right-hand side,
`2^{-n} tr(τ_t(Z_x) Z_x) ≥ 1 - 2 ∑_{m ≥ 8} k_m 2^{m - k_m}` (lines 1684-1691, 1838-1839); `mainW_memory` states that
this series converges. -/
theorem fastW_memory {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    (x : Fin n) :
    (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).im = 0 ∧
      1 - 2 * ∑' m : {m : ℕ // 8 ≤ m},
          (wordLen m : ℝ) * (2 : ℝ) ^ (((m : ℕ) : ℤ) - (wordLen m : ℤ)) ≤
        ((2 : ℝ) ^ n)⁻¹ *
          (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by sorry

/-- Local spin memory persists for all time also for the fast family: one constant `c > 0` bounds
`2^{-n} tr(τ_t(Z_x) Z_x)` from below for all `λ ∈ [0,1]`, all `n`, every realization, all real `t` and all sites `x`
(lines 1838-1839, "The estimates of Section 5.1 apply unchanged"). Proved from `fastW_memory` and
`memory_bound_pos`. -/
theorem fastW_memory_persists : ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
    ∀ (γ : ℝ) (n : ℕ) (ω : Disorder n) (t : ℝ) (x : Fin n),
      c ≤ ((2 : ℝ) ^ n)⁻¹ *
        (trace (heisenberg (hamiltonian (fastW lam) γ ω) t (pauliZ x) * pauliZ x)).re := by sorry

/-- The bound (5.2) for the fast family: `‖τ_t(M_b) - M_b‖ ≤ 2` for every realization and every real `t` (lines
1684-1691, 1838-1839). -/
theorem fastW_cut {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ} (ω : Disorder n) (t : ℝ)
    {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    ‖heisenberg (hamiltonian (fastW lam) γ ω) t (leftZ n b) - leftZ n b‖ ≤ 2 := by sorry

/-- For the fast family too, the maximal net charge transfer across any cut is at most one, for every realization (lines
1727-1730, 1838-1839). -/
theorem fastW_charge_transfer {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (γ : ℝ) {n : ℕ}
    (ω : Disorder n) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    maxChargeTransfer (hamiltonian (fastW lam) γ ω) b ≤ 1 ∧
      ∀ t : ℝ, ‖heisenberg (hamiltonian (fastW lam) γ ω) t (rightCharge n b) - rightCharge n b‖ ≤ 1 := by sorry

end SpinCorrelations

end
