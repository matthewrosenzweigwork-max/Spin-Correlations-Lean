module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.ProjP0_isProjection
public import SpinCorrelations.Frozen.A1.SignSeq_bijOn
public import SpinCorrelations.Frozen.A1.SignSeq_first_last
public import SpinCorrelations.Frozen.A2.DeltaPhi_bound
public import SpinCorrelations.Frozen.A2.Diagonal_lla
public import SpinCorrelations.Frozen.A2.Diagonal_pair_bound
public import SpinCorrelations.Frozen.A2.Doublet
public import SpinCorrelations.Frozen.A2.ExistsUnique_isSpectralProjection
public import SpinCorrelations.Frozen.A2.Free_conserved
public import SpinCorrelations.Frozen.A2.Free_eigenvectors
public import SpinCorrelations.Frozen.A2.Free_gap_le
public import SpinCorrelations.Frozen.A2.Mem_neutralWordSpace
public import SpinCorrelations.Frozen.A2.NeutralWordSpace_decomposition
public import SpinCorrelations.Frozen.A2.Superposition_cov
public import SpinCorrelations.Frozen.A2.Superposition_perturbation
public import SpinCorrelations.Frozen.A2.WordProjAt_commute
public import SpinCorrelations.Frozen.C2.CentralSpacing_exponent
public import SpinCorrelations.Frozen.C2.Exists_isAdmissibleLaw
public import SpinCorrelations.Frozen.C2.ExponentIntegral_two
public import SpinCorrelations.Frozen.C2.FormProduct_two
public import SpinCorrelations.Frozen.C2.FormProduct_two_sublevel
public import SpinCorrelations.Frozen.C2.Measurable_spacings
public import SpinCorrelations.Frozen.C2.OpK_central_levels
public import SpinCorrelations.Frozen.C2.SmallSpacing_exponent
public import SpinCorrelations.Lib.Chain.Glue

/-!
The theorems of `Challenge.lean` are proved in the library `SpinCorrelations`, under the same names and from the same
definitions. This file imports the modules that contain them. `lake comparator` checks that every statement and every
definition behind it is the same on both sides, and checks the proofs.
-/
