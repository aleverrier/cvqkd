import CVQKD.Finite.Domination
import CVQKD.Continuous.Domination
import CVQKD.Gaussian.RadialTail
import CVQKD.Fock.CoherentTensor
import CVQKD.Fock.LowDegree
import CVQKD.Fock.LinearContraction
import CVQKD.Resolution.FiniteResolution
import CVQKD.Resolution.CutoffNorm
import CVQKD.Operator.FiniteEnergy

import CVQKD.Invariant.Domination
import CVQKD.Invariant.CutoffContinuity
import CVQKD.Invariant.PhysicalInterfaces
import CVQKD.Purification.PhysicalRecovery
import CVQKD.VirtualSymmetry.CutoffReduction
import CVQKD.VirtualSymmetry.ComponentAveragingProperties
import CVQKD.TraceClass.TraceNormSandwichContinuity
import CVQKD.Energy.Endpoints
import CVQKD.VirtualSymmetry.ArbitraryInputReduction
import CVQKD.Components.BobLaw
import CVQKD.Components.OpticalTotality
import CVQKD.Components.GaussianMoments
import CVQKD.Components.RecordMoments
import CVQKD.Components.MarginalFields
import CVQKD.Components.OneCopyConditionalSpectrum
import CVQKD.Components.UnconditionalBoundaryCases
import CVQKD.Components.ActualClippingLosses

import CVQKD.Parallel.Probability

import CVQKD.Parallel.ClippingAssembly

import CVQKD.Parallel.Reconciliation

import CVQKD.Parallel.Extraction

import CVQKD.Parallel.SourceReplacement

import CVQKD.Integration.ClippingLossBridge
import CVQKD.Integration.ThermalLosses
import CVQKD.Integration.ExtractionBridge
import CVQKD.Integration.ProtocolSecurity

import CVQKD.Security.ClassicalProducts
import CVQKD.Security.ClassicalRefinement
import CVQKD.Security.FiniteKeys
import CVQKD.Security.JointSecurity
import CVQKD.Benchmark.Security
import CVQKD.Security.OutputProperties
import CVQKD.Security.ProtocolAbort
import CVQKD.Security.ProtocolJoint
import CVQKD.Security.ProtocolOutput
import CVQKD.Security.PublicKeys

import CVQKD.Channels.Algebra
import CVQKD.Channels.ConditionalSource
import CVQKD.Channels.Normal
import CVQKD.Channels.PM
import CVQKD.Channels.Protocol
import CVQKD.Channels.SourceApproximation
import CVQKD.Channels.SourceConvergence
import CVQKD.Channels.SourceSeries
import CVQKD.Channels.SourceState
import CVQKD.Security.ChannelSecurity

import CVQKD.Amplitude.ProtocolCore
import CVQKD.Amplitude.Benchmark
import CVQKD.Holevo.Application
import CVQKD.SecondSimplification.Benchmark
import CVQKD.SecondSimplification.ProjectedBenchmark
import CVQKD.Holevo.ProjectedSecondApplication
import CVQKD.ThreeStatistic.Regression
import CVQKD.HolevoScore
import CVQKD.Batched
import CVQKD.V035

/-! Certified transfer, scalar tail, physical coherent vectors, finite projected
resolution, full-coherent finite-energy domination, and actual U(n) fixed-sector
and cutoff identification with exact ranks and direct invariant-vector domination.
The finite Haar channel is uniform on all operators. The actual invariant
canonical purification, its physical marginals and supports, its direct
full-coherent comparison, and flagged CPTP recovery cover arbitrary supported
trace-class attacks with unrestricted Hilbert-space Eve. The actual
continuous-outcome virtual-symmetry reduction on physical cutoff inputs now
has a complete proof conditional only on explicit component certificates,
with the exact trace-norm error and Gaussian-reference coefficient.
The actual whole-block heterodyne ball has its exact Gamma spectrum and
ambient high-energy bound. Its accepted-output truncation estimate retains
arbitrary separable Eve, and the separate arbitrary-input endpoint adds
q+2*sqrt(q) once to the same witness and reference conclusion.
The original full components have their exact optical kernels, full retained
classical Gaussian density, Bob-only Gaussian marginal and coordinate products.
The actual recorded means and covariances have the exact conjugation convention.
Their covariance expressions have physicality and compact-domain parameter
bounds. The actual Bob/Eve marginal fields have genuine trace-norm regularity
and weighted averaging. The existing one-copy Bob-conditioned Eve operator
has its actual positive thermal spectrum, with a trace-norm rank-one series
and support equality, including zero thermal ratio. The actual conditional
Alice operator is identified by its full optical kernel with a constructed
displaced thermal operator. A constructed full squeezing unitary identifies
the actual honest two-mode normal form and the opposite unconditional Eve
spectrum. Both literal finite-copy Eve operators have their genuine trace-norm
positive spectral resolutions. Their exact bounded-CFC clipping losses are
positive trace-class sandwiches with all-index weighted trace identities.
The integrated thermal concentration and continuous clipping witness construct
every original component-certificate field with the unchanged constants.
No proposals or experiments are imported. The actual joint-key and abort
output now has its literal half-trace-distance bound, exact Bob marginal,
probabilistic correctness, positivity and trace preservation under ideal
authenticated message delivery. Direct mixed-state source replacement now
constructs the general whole-block Schrodinger CPTP action, its trace-norm
approximation and exact full record/Eve density transport. The same actual
joint-key/abort theorem holds in native Gaussian preparation coordinates. -/
