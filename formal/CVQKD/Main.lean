import CVQKD.V035.IntegratedSecurity

/-! Public unversioned entry point re-exporting the checked finite-key CVQKD
security theorems from `CVQKD.V035.IntegratedSecurity`. All 523 underlying
`.lean` modules in `formal/` remain byte-for-byte identical to the checked
formalisation snapshot. -/
namespace CVQKD.Main

/-- Finite-key composable security and correctness of Gaussian-modulated
heterodyne CVQKD without active symmetrisation (Theorem 4.1 of the paper). -/
alias finite_key_security := CVQKD.V035.integrated_finite_key_security

/-- Constructive grid-rounded specialisation of `finite_key_security`
discharging the tangent-rounding and positive-multiplier hypotheses. -/
alias finite_key_security_grid := CVQKD.V035.integrated_finite_key_security_grid

end CVQKD.Main
