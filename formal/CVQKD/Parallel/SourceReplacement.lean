import CVQKD.Parallel.SourceReplacement.Channel
import CVQKD.Parallel.SourceReplacement.Coordinates

/-!
# Exact optical source replacement (scoped task root)

* `opticalSource`, `hasSum_opticalSource`, `opticalSource_norm`: the literal
  normalized n-copy diagonal occupation source in the original AB space.
* `aliceBra_source`, `conditionalScalar_eq_rpow`: the exact conditional coherent
  vector, before any normalization, cutoff, or attack.
* `aliceDensity_eq`, `preparation_abs_det`, `preparation_map_aliceLaw`,
  `inverse_map_gaussianLaw`: every ordinary-volume normalization and inverse.
* `aliceBra_commutes_blockMap`: the actual partial bra commutes with every
  bounded linear map on the entire transmitted subsystem.
* `sourceReplacement_density`: equality in the project's existing full
  record/Eve Hermitian trace-class density model after every block isometry.
* `sourceReplacement_classicalProcessing`: native Gaussian-modulation and EB
  outputs agree for common measurable event processing; both fields are
  trace-norm integrable. No independence of attacked data is assumed.
* `blockChannel_completelyPositive`, `blockChannel_trace`,
  `attackedState_eq_channel`: connection to the existing trace-class sandwich API.

This root is intentionally not added to the shared CVQKD root or registries.
It supplies the full isometric endpoint, not an unproved identification of all
infinite-dimensional CPTP attacks with a dilation/purification.
-/
