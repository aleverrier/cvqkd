import CVQKD.Parallel.Reconciliation.ReferenceLaw
import CVQKD.Parallel.Reconciliation.PrehashCorrectness
import CVQKD.Parallel.Reconciliation.Upstream

/-!
# Actual reconciliation and the pre-hashing interface

This task root covers the literal dimension-eight map, all-input finite
announcements, the Gaussian reference identity, deterministic reconstruction,
actual certified-box acceptance, and arbitrary-separable-Eve pre-hashing
transport with the full public transcript.

`ReconciliationProtocol.arbitraryInput_prehash` is a conditional formal
deduction from the existing explicit `ComponentCertificates`; this does not
prove those analytic certificates. No privacy-amplification or final secrecy
theorem is asserted here. See the scoped audit and declaration-level evidence.
-/
