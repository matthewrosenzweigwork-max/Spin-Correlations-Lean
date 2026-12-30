module

public import SpinCorrelations.Definitions
public import SpinCorrelations.Frozen.A1.Eight_le_log
public import SpinCorrelations.Frozen.A1.OpJ_equal
public import SpinCorrelations.Frozen.A1.OpJ_minus_plus
public import SpinCorrelations.Frozen.A1.OpJ_plus_minus
public import SpinCorrelations.Frozen.A2.OpJ_properties
public import SpinCorrelations.Frozen.A2.Tendsto_rpow_mul_exp_neg_log_sq
public import SpinCorrelations.Frozen.B1.MainW_cov_decay
public import SpinCorrelations.Frozen.B1.MainW_cov_decay_neutral
public import SpinCorrelations.Frozen.B2.Example_geometry
public import SpinCorrelations.Frozen.B2.MainW_example_limit
public import SpinCorrelations.Frozen.B2.MainW_example_limit_neutral
public import SpinCorrelations.Frozen.B2.MainW_interleaved_upper
public import SpinCorrelations.Frozen.B2.MainW_no_distance_bound
public import SpinCorrelations.Frozen.C1.Correlations
public import SpinCorrelations.Frozen.C1.Exists_correlation_margin
public import SpinCorrelations.Frozen.C1.Lam_window_iff
public import SpinCorrelations.Frozen.C1.MainW_not_stretched_clustering
public import SpinCorrelations.Frozen.C1.WordZZ_covariance

/-!
The theorems of `Challenge.lean` are proved in the library `SpinCorrelations`, under the same names and from the same
definitions. This file imports the modules that contain them. `lake comparator` checks that every statement and every
definition behind it is the same on both sides, and checks the proofs.
-/
