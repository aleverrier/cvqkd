import CVQKD.Main
import CVQKD.V035.IntegratedSecurity
import CVQKD.V035.Output
import CVQKD.V035.Entropy
import CVQKD.V035.Asymptotic

/-! Quick endpoint type and axiom verification for the principal finite-key
CVQKD theorems. Run after `lake build CVQKD.Main CVQKD.V035`:

    lake env lean -DautoImplicit=false scripts/verify_endpoints.lean
-/

#check @CVQKD.Main.finite_key_security
#check @CVQKD.Main.finite_key_security_grid
#check @CVQKD.V035.integrated_finite_key_security
#check @CVQKD.V035.integrated_finite_key_security_grid
#check @CVQKD.V035.native_output_contract
#check @CVQKD.V035.normalized_good_prehash_witness
#check @CVQKD.V035.deFinettiCoefficient_isBigO
#check @CVQKD.V035.deltaFin_logarithmic_div_tendsto_zero

#print axioms CVQKD.Main.finite_key_security
#print axioms CVQKD.Main.finite_key_security_grid
#print axioms CVQKD.V035.integrated_finite_key_security
#print axioms CVQKD.V035.integrated_finite_key_security_grid
#print axioms CVQKD.V035.native_output_contract
#print axioms CVQKD.V035.normalized_good_prehash_witness
#print axioms CVQKD.V035.deFinettiCoefficient_isBigO
#print axioms CVQKD.V035.deltaFin_logarithmic_div_tendsto_zero
