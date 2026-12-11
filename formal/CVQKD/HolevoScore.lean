import CVQKD.HolevoScore.AffineSecurity
import CVQKD.HolevoScore.Application
import CVQKD.HolevoScore.ApplicationCompleteness
import CVQKD.HolevoScore.ApplicationNumbers
import CVQKD.HolevoScore.ApplicationParameters
import CVQKD.HolevoScore.BenchmarkCertificate
import CVQKD.HolevoScore.BenchmarkScalars
import CVQKD.HolevoScore.BenchmarkWitness
import CVQKD.HolevoScore.Certificate
import CVQKD.HolevoScore.Completeness
import CVQKD.HolevoScore.Concentration
import CVQKD.HolevoScore.ConvexMGF
import CVQKD.HolevoScore.CovarianceMatrix
import CVQKD.HolevoScore.EntropyIntegral
import CVQKD.HolevoScore.Geometry
import CVQKD.HolevoScore.Kernel.Abort
import CVQKD.HolevoScore.Kernel.Adapter
import CVQKD.HolevoScore.Kernel.Base
import CVQKD.HolevoScore.Kernel.Correctness
import CVQKD.HolevoScore.Kernel.GoodDiagonal
import CVQKD.HolevoScore.Kernel.Joint
import CVQKD.HolevoScore.Kernel.Native
import CVQKD.HolevoScore.Kernel.Output
import CVQKD.HolevoScore.Kernel.Prehash
import CVQKD.HolevoScore.Kernel.Properties
import CVQKD.HolevoScore.Kernel.Resource
import CVQKD.HolevoScore.Kernel.SubnormalPrehash
import CVQKD.HolevoScore.Kernel.Transition
import CVQKD.HolevoScore.Majorant
import CVQKD.HolevoScore.MajorantGradient
import CVQKD.HolevoScore.MajorantRounding
import CVQKD.HolevoScore.Matrix
import CVQKD.HolevoScore.NumericBounds
import CVQKD.HolevoScore.Protocol
import CVQKD.HolevoScore.QuadraticForm
import CVQKD.HolevoScore.Reconstruction
import CVQKD.HolevoScore.Regularization
import CVQKD.HolevoScore.Schur
import CVQKD.HolevoScore.Security

/-! Complete one-score protocol library: global scalar majorant, actual-law tails,
quantized reconstruction, native joint-key/abort security, and honest completeness.
Canonical full-closure evidence is recorded separately from focused checks. -/
