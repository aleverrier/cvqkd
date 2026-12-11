import CVQKD.HolevoScore.BenchmarkCertificate

/-! Generated interval proofs for the fixed score-completeness anchor. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace CVQKD.HolevoScore.BenchmarkScalars
open NumericBounds

def seed0 : ℝ := BenchmarkCertificate.alice

theorem seed0_bound : Bounds seed0 (2 / 1 : ℝ) (2 / 1 : ℝ) := by
  exact BenchmarkCertificate.alice_bounds

def seed1 : ℝ := BenchmarkCertificate.bob

theorem seed1_bound : Bounds seed1 (40852803280064855391 / 25000000000000000000 : ℝ) (6536448524810376863 / 4000000000000000000 : ℝ) := by
  exact BenchmarkCertificate.bob_bounds

def seed2 : ℝ := BenchmarkCertificate.realCorrelation

theorem seed2_bound : Bounds seed2 (112334976252295816239 / 100000000000000000000 : ℝ) (112334976252295816249 / 100000000000000000000 : ℝ) := by
  exact BenchmarkCertificate.realCorrelation_bounds

def seed3 : ℝ := BenchmarkCertificate.imagCorrelation

theorem seed3_bound : Bounds seed3 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact BenchmarkCertificate.imagCorrelation_bounds

def v4 : ℝ := (3877561 / 1000000 : ℝ)

theorem v4_bound : Bounds v4 (3877561 / 1000000 : ℝ) (3877561 / 1000000 : ℝ) := by
  constructor <;> norm_num [Bounds, v4]

def v5 : ℝ := (1104181 / 100000 : ℝ)

theorem v5_bound : Bounds v5 (1104181 / 100000 : ℝ) (1104181 / 100000 : ℝ) := by
  constructor <;> norm_num [Bounds, v5]

def v6 : ℝ := (-3109041 / 250000 : ℝ)

theorem v6_bound : Bounds v6 (-3109041 / 250000 : ℝ) (-3109041 / 250000 : ℝ) := by
  constructor <;> norm_num [Bounds, v6]

def v7 : ℝ := (0 / 1 : ℝ)

theorem v7_bound : Bounds v7 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v7]

def v8 : ℝ := (100000000 / 1 : ℝ)

theorem v8_bound : Bounds v8 (100000000 / 1 : ℝ) (100000000 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v8]

def v9 : ℝ := (1001 / 500 : ℝ)

theorem v9_bound : Bounds v9 (1001 / 500 : ℝ) (1001 / 500 : ℝ) := by
  constructor <;> norm_num [Bounds, v9]

def v10 : ℝ := (409 / 250 : ℝ)

theorem v10_bound : Bounds v10 (409 / 250 : ℝ) (409 / 250 : ℝ) := by
  constructor <;> norm_num [Bounds, v10]

def v11 : ℝ := (1183493 / 100000 : ℝ)

theorem v11_bound : Bounds v11 (1183493 / 100000 : ℝ) (1183493 / 100000 : ℝ) := by
  constructor <;> norm_num [Bounds, v11]

def v12 : ℝ := (-5740919 / 500000 : ℝ)

theorem v12_bound : Bounds v12 (-5740919 / 500000 : ℝ) (-5740919 / 500000 : ℝ) := by
  constructor <;> norm_num [Bounds, v12]

def v13 : ℝ := (1 / 262144 : ℝ)

theorem v13_bound : Bounds v13 (1 / 262144 : ℝ) (1 / 262144 : ℝ) := by
  constructor <;> norm_num [Bounds, v13]

def v14 : ℝ := (4194304 / 1 : ℝ)

theorem v14_bound : Bounds v14 (4194304 / 1 : ℝ) (4194304 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v14]

def v15 : ℝ := v4*seed0

theorem v15_bound : Bounds v15 (3877561 / 500000 : ℝ) (3877561 / 500000 : ℝ) := by
  exact NumericBounds.mul v4_bound seed0_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v16 : ℝ := v5*seed1

theorem v16_bound : Bounds v16 (1804355567143411683619 / 100000000000000000000 : ℝ) (902177783571705841871 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v5_bound seed1_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v17 : ℝ := v15+v16

theorem v17_bound : Bounds v17 (2579867767143411683619 / 100000000000000000000 : ℝ) (1289933883571705841871 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v15_bound v16_bound (by norm_num) (by norm_num)

def v18 : ℝ := v6*seed2

theorem v18_bound : Bounds v18 (-1397016187609656147387 / 100000000000000000000 : ℝ) (-698508093804828073631 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v6_bound seed2_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v19 : ℝ := v17+v18

theorem v19_bound : Bounds v19 (147856447441719442029 / 12500000000000000000 : ℝ) (7392822372085972103 / 625000000000000000 : ℝ) := by
  exact NumericBounds.add v17_bound v18_bound (by norm_num) (by norm_num)

def v20 : ℝ := v7*seed3

theorem v20_bound : Bounds v20 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v7_bound seed3_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v21 : ℝ := v19+v20

theorem v21_bound : Bounds v21 (147856447441719442029 / 12500000000000000000 : ℝ) (7392822372085972103 / 625000000000000000 : ℝ) := by
  exact NumericBounds.add v19_bound v20_bound (by norm_num) (by norm_num)

def v22 : ℝ := Real.sqrt v10

theorem v22_bound : Bounds v22 (127906215642555854643 / 100000000000000000000 : ℝ) (31976553910638963661 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v10_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v23 : ℝ := v13*v22

theorem v23_bound : Bounds v23 (487923491068099 / 100000000000000000000 : ℝ) (4879234910681 / 1000000000000000000 : ℝ) := by
  exact NumericBounds.mul v13_bound v22_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v24 : ℝ := v13*v13

theorem v24_bound : Bounds v24 (727595761 / 50000000000000000000 : ℝ) (1455191523 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v13_bound v13_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v25 : ℝ := (4 / 1 : ℝ)

theorem v25_bound : Bounds v25 (4 / 1 : ℝ) (4 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v25]

def v26 : ℝ := 1/v25

theorem v26_bound : Bounds v26 (1 / 4 : ℝ) (1 / 4 : ℝ) := by
  exact NumericBounds.inv v25_bound (by norm_num) (by norm_num) (by norm_num)

def v27 : ℝ := v24*v26

theorem v27_bound : Bounds v27 (9094947 / 2500000000000000000 : ℝ) (363797881 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v24_bound v26_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v28 : ℝ := v23+v27

theorem v28_bound : Bounds v28 (487923854865979 / 100000000000000000000 : ℝ) (487923854865981 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v23_bound v27_bound (by norm_num) (by norm_num)

def v29 : ℝ := v5*v28

theorem v29_bound : Bounds v29 (1077512499979543 / 20000000000000000000 : ℝ) (2693781249948869 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v5_bound v28_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v30 : ℝ := -v6

theorem v30_bound : Bounds v30 (3109041 / 250000 : ℝ) (3109041 / 250000 : ℝ) := by
  exact NumericBounds.neg v6_bound (by norm_num) (by norm_num)

def v31 : ℝ := (2 / 1 : ℝ)

theorem v31_bound : Bounds v31 (2 / 1 : ℝ) (2 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v31]

def v32 : ℝ := v30*v31

theorem v32_bound : Bounds v32 (3109041 / 125000 : ℝ) (3109041 / 125000 : ℝ) := by
  exact NumericBounds.mul v30_bound v31_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v33 : ℝ := Real.sqrt v9

theorem v33_bound : Bounds v33 (70746024623295972163 / 50000000000000000000 : ℝ) (141492049246591944327 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v9_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v34 : ℝ := v32*v33

theorem v34_bound : Bounds v34 (1759618329126693860717 / 50000000000000000000 : ℝ) (3519236658253387721459 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v32_bound v33_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v35 : ℝ := 1/v31

theorem v35_bound : Bounds v35 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v31_bound (by norm_num) (by norm_num) (by norm_num)

def v36 : ℝ := v13*v35

theorem v36_bound : Bounds v36 (1 / 524288 : ℝ) (1 / 524288 : ℝ) := by
  exact NumericBounds.mul v13_bound v35_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v37 : ℝ := (8 / 1 : ℝ)

theorem v37_bound : Bounds v37 (8 / 1 : ℝ) (8 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v37]

def v38 : ℝ := v10*v37

theorem v38_bound : Bounds v38 (1636 / 125 : ℝ) (1636 / 125 : ℝ) := by
  exact NumericBounds.mul v10_bound v37_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v39 : ℝ := Real.sqrt v38

theorem v39_bound : Bounds v39 (361773409747040419493 / 100000000000000000000 : ℝ) (180886704873520209747 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v38_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v40 : ℝ := 1/v14

theorem v40_bound : Bounds v40 (5960464477539 / 25000000000000000000 : ℝ) (23841857910157 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.inv v14_bound (by norm_num) (by norm_num) (by norm_num)

def v41 : ℝ := v39*v40

theorem v41_bound : Bounds v41 (17250700461723 / 20000000000000000000 : ℝ) (4312675115431 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.mul v39_bound v40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v42 : ℝ := v36+v41

theorem v42_bound : Bounds v42 (55397673117973 / 20000000000000000000 : ℝ) (27698836558987 / 10000000000000000000 : ℝ) := by
  exact NumericBounds.add v36_bound v41_bound (by norm_num) (by norm_num)

def v43 : ℝ := v34*v42

theorem v43_bound : Bounds v43 (9747876100935441 / 100000000000000000000 : ℝ) (4873938050467809 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v34_bound v42_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v44 : ℝ := v29+v43

theorem v44_bound : Bounds v44 (3783859650208289 / 25000000000000000000 : ℝ) (3783859650208339 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v29_bound v43_bound (by norm_num) (by norm_num)

def v45 : ℝ := (28 / 1 : ℝ)

theorem v45_bound : Bounds v45 (28 / 1 : ℝ) (28 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v45]

def v46 : ℝ := 1/v8

theorem v46_bound : Bounds v46 (1 / 100000000 : ℝ) (1 / 100000000 : ℝ) := by
  exact NumericBounds.inv v8_bound (by norm_num) (by norm_num) (by norm_num)

def v47 : ℝ := v45*v46

theorem v47_bound : Bounds v47 (7 / 25000000 : ℝ) (7 / 25000000 : ℝ) := by
  exact NumericBounds.mul v45_bound v46_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v48 : ℝ := Real.sqrt v47

theorem v48_bound : Bounds v48 (52915026221291811 / 100000000000000000000 : ℝ) (13228756555322953 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v47_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v49 : ℝ := (1 / 1 : ℝ)

theorem v49_bound : Bounds v49 (1 / 1 : ℝ) (1 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v49]

def v50 : ℝ := v48+v49

theorem v50_bound : Bounds v50 (100052915026221291811 / 100000000000000000000 : ℝ) (25013228756555322953 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v48_bound v49_bound (by norm_num) (by norm_num)

def v51 : ℝ := (14 / 1 : ℝ)

theorem v51_bound : Bounds v51 (14 / 1 : ℝ) (14 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v51]

def v52 : ℝ := 1/v8

theorem v52_bound : Bounds v52 (1 / 100000000 : ℝ) (1 / 100000000 : ℝ) := by
  exact NumericBounds.inv v8_bound (by norm_num) (by norm_num) (by norm_num)

def v53 : ℝ := v51*v52

theorem v53_bound : Bounds v53 (7 / 50000000 : ℝ) (7 / 50000000 : ℝ) := by
  exact NumericBounds.mul v51_bound v52_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v54 : ℝ := v50+v53

theorem v54_bound : Bounds v54 (100052929026221291811 / 100000000000000000000 : ℝ) (25013232256555322953 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v50_bound v53_bound (by norm_num) (by norm_num)

def v55 : ℝ := (254 / 1 : ℝ)

theorem v55_bound : Bounds v55 (254 / 1 : ℝ) (254 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v55]

def v56 : ℝ := 1/v8

theorem v56_bound : Bounds v56 (1 / 100000000 : ℝ) (1 / 100000000 : ℝ) := by
  exact NumericBounds.inv v8_bound (by norm_num) (by norm_num) (by norm_num)

def v57 : ℝ := v55*v56

theorem v57_bound : Bounds v57 (127 / 50000000 : ℝ) (127 / 50000000 : ℝ) := by
  exact NumericBounds.mul v55_bound v56_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v58 : ℝ := Real.sqrt v57

theorem v58_bound : Bounds v58 (159373774505092273 / 100000000000000000000 : ℝ) (79686887252546137 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v57_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v59 : ℝ := v49-v58

theorem v59_bound : Bounds v59 (49920313112747453863 / 50000000000000000000 : ℝ) (99840626225494907727 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v49_bound v58_bound (by norm_num) (by norm_num)

def v60 : ℝ := (98 / 1 : ℝ)

theorem v60_bound : Bounds v60 (98 / 1 : ℝ) (98 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v60]

def v61 : ℝ := 1/v8

theorem v61_bound : Bounds v61 (1 / 100000000 : ℝ) (1 / 100000000 : ℝ) := by
  exact NumericBounds.inv v8_bound (by norm_num) (by norm_num) (by norm_num)

def v62 : ℝ := v60*v61

theorem v62_bound : Bounds v62 (49 / 50000000 : ℝ) (49 / 50000000 : ℝ) := by
  exact NumericBounds.mul v60_bound v61_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v63 : ℝ := Real.sqrt v62

theorem v63_bound : Bounds v63 (98994949366116653 / 100000000000000000000 : ℝ) (49497474683058327 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v62_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v64 : ℝ := v63+v49

theorem v64_bound : Bounds v64 (100098994949366116653 / 100000000000000000000 : ℝ) (50049497474683058327 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v63_bound v49_bound (by norm_num) (by norm_num)

def v65 : ℝ := (49 / 1 : ℝ)

theorem v65_bound : Bounds v65 (49 / 1 : ℝ) (49 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v65]

def v66 : ℝ := 1/v8

theorem v66_bound : Bounds v66 (1 / 100000000 : ℝ) (1 / 100000000 : ℝ) := by
  exact NumericBounds.inv v8_bound (by norm_num) (by norm_num) (by norm_num)

def v67 : ℝ := v65*v66

theorem v67_bound : Bounds v67 (49 / 100000000 : ℝ) (49 / 100000000 : ℝ) := by
  exact NumericBounds.mul v65_bound v66_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v68 : ℝ := v64+v67

theorem v68_bound : Bounds v68 (100099043949366116653 / 100000000000000000000 : ℝ) (50049521974683058327 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v64_bound v67_bound (by norm_num) (by norm_num)

def v69 : ℝ := v21*v54

theorem v69_bound : Bounds v69 (59173882567822296103 / 5000000000000000000 : ℝ) (1183477651356445922321 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v21_bound v54_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v70 : ℝ := v69+v44

theorem v70_bound : Bounds v70 (73968299174690422201 / 6250000000000000000 : ℝ) (1183492786795046755677 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v69_bound v44_bound (by norm_num) (by norm_num)

def v71 : ℝ := 1/v59

theorem v71_bound : Bounds v71 (100159628179960669373 / 100000000000000000000 : ℝ) (160255405087937071 / 160000000000000000 : ℝ) := by
  exact NumericBounds.inv v59_bound (by norm_num) (by norm_num) (by norm_num)

def v72 : ℝ := v11*v71

theorem v72_bound : Bounds v72 (592691094167930962391 / 50000000000000000000 : ℝ) (1185382188335861924807 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v11_bound v71_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v73 : ℝ := v12+v72

theorem v73_bound : Bounds v73 (18599194167930962391 / 50000000000000000000 : ℝ) (37198388335861924807 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v12_bound v72_bound (by norm_num) (by norm_num)

def v74 : ℝ := seed0*v68

theorem v74_bound : Bounds v74 (100099043949366116653 / 50000000000000000000 : ℝ) (50049521974683058327 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.mul seed0_bound v68_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v75 : ℝ := seed1*v68

theorem v75_bound : Bounds v75 (81786531019720404139 / 50000000000000000000 : ℝ) (163573062039440808291 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul seed1_bound v68_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def log76 : ℝ := Real.log (425742848 / 244140625 : ℝ)

theorem log76_bound : Bounds log76 (13902278239151177753 / 25000000000000000000 : ℝ) (55609112956604711013 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (181602223 / 669883473 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v77 : ℝ := (-21 / 1 : ℝ)

theorem v77_bound : Bounds v77 (-21 / 1 : ℝ) (-21 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v77]

def log78 : ℝ := Real.log (2 / 1 : ℝ)

theorem log78_bound : Bounds log78 (69314718055994530941 / 100000000000000000000 : ℝ) (17328679513998632737 / 25000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (1 / 3 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v79 : ℝ := v77*log78

theorem v79_bound : Bounds v79 (-363902269793971287477 / 25000000000000000000 : ℝ) (-1455609079175885149761 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v77_bound log78_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v80 : ℝ := v79+log76

theorem v80_bound : Bounds v80 (-87499997888705027431 / 6250000000000000000 : ℝ) (-349999991554820109687 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v79_bound log76_bound (by norm_num) (by norm_num)

def log81 : ℝ := Real.log (831529 / 1000000000000 : ℝ)

theorem log81_bound : Bounds log81 (-87499997888705027431 / 6250000000000000000 : ℝ) (-349999991554820109687 / 25000000000000000000 : ℝ) := by
  change Bounds (Real.log (831529 / 1000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (425742848 / 244140625 : ℝ)) (-21 : ℤ) (by norm_num) (by norm_num)]
  convert v80_bound using 1
  norm_num [seed0, seed1, seed2, seed3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, log76, v77, log78, v79, v80]

def v82 : ℝ := Real.exp (-14 : ℝ)

theorem v82_bound : Bounds v82 (0 / 1 : ℝ) (831529 / 1000000000000 : ℝ) := by
  constructor
  · simpa only [v82, zero_div] using (Real.exp_pos (-14 : ℝ)).le
  · calc
      Real.exp (-14 : ℝ) ≤ Real.exp (Real.log (831529 / 1000000000000 : ℝ)) :=
        Real.exp_le_exp.mpr ((by norm_num : (-14 : ℝ) ≤ (-87499997888705027431 / 6250000000000000000 : ℝ)).trans log81_bound.1)
      _ = (831529 / 1000000000000 : ℝ) := Real.exp_log (by norm_num)

def log83 : ℝ := Real.log (140737488355328 / 95367431640625 : ℝ)

theorem log83_bound : Bounds log83 (38915923763542205059 / 100000000000000000000 : ℝ) (1945796188177110253 / 5000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (45370056714703 / 236104919995953 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v84 : ℝ := (-67 / 1 : ℝ)

theorem v84_bound : Bounds v84 (-67 / 1 : ℝ) (-67 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v84]

def v85 : ℝ := v84*log78

theorem v85_bound : Bounds v85 (-1161021527437908393379 / 25000000000000000000 : ℝ) (-4644086109751633573047 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v84_bound log78_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v86 : ℝ := v85+log83

theorem v86_bound : Bounds v86 (-4605170185988091368457 / 100000000000000000000 : ℝ) (-4605170185988091367987 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v85_bound log83_bound (by norm_num) (by norm_num)

def log87 : ℝ := Real.log (1 / 100000000000000000000 : ℝ)

theorem log87_bound : Bounds log87 (-4605170185988091368457 / 100000000000000000000 : ℝ) (-4605170185988091367987 / 100000000000000000000 : ℝ) := by
  change Bounds (Real.log (1 / 100000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (140737488355328 / 95367431640625 : ℝ)) (-67 : ℤ) (by norm_num) (by norm_num)]
  convert v86_bound using 1
  norm_num [seed0, seed1, seed2, seed3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, log76, v77, log78, v79, v80, log81, v82, log83, v84, v85, v86]

def v88 : ℝ := Real.exp (-49 : ℝ)

theorem v88_bound : Bounds v88 (0 / 1 : ℝ) (1 / 100000000000000000000 : ℝ) := by
  constructor
  · simpa only [v88, zero_div] using (Real.exp_pos (-49 : ℝ)).le
  · calc
      Real.exp (-49 : ℝ) ≤ Real.exp (Real.log (1 / 100000000000000000000 : ℝ)) :=
        Real.exp_le_exp.mpr ((by norm_num : (-49 : ℝ) ≤ (-4605170185988091368457 / 100000000000000000000 : ℝ)).trans log87_bound.1)
      _ = (1 / 100000000000000000000 : ℝ) := Real.exp_log (by norm_num)

def v89 : ℝ := v88*v31

theorem v89_bound : Bounds v89 (0 / 1 : ℝ) (1 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v88_bound v31_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v90 : ℝ := v82+v89

theorem v90_bound : Bounds v90 (0 / 1 : ℝ) (41576450000001 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v82_bound v89_bound (by norm_num) (by norm_num)

abbrev mean := v21

theorem mean_bounds : NumericBounds.Bounds mean (147856447441719442029 / 12500000000000000000 : ℝ) (7392822372085972103 / 625000000000000000 : ℝ) := v21_bound

abbrev reconstruction := v44

theorem reconstruction_bounds : NumericBounds.Bounds reconstruction (3783859650208289 / 25000000000000000000 : ℝ) (3783859650208339 / 25000000000000000000 : ℝ) := v44_bound

abbrev kappaPlus := v54

theorem kappaPlus_bounds : NumericBounds.Bounds kappaPlus (100052929026221291811 / 100000000000000000000 : ℝ) (25013232256555322953 / 25000000000000000000 : ℝ) := v54_bound

abbrev kappaMinus := v59

theorem kappaMinus_bounds : NumericBounds.Bounds kappaMinus (49920313112747453863 / 50000000000000000000 : ℝ) (99840626225494907727 / 100000000000000000000 : ℝ) := v59_bound

abbrev honestThreshold := v70

theorem honestThreshold_bounds : NumericBounds.Bounds honestThreshold (73968299174690422201 / 6250000000000000000 : ℝ) (1183492786795046755677 / 100000000000000000000 : ℝ) := v70_bound

abbrev holevoCap := v73

theorem holevoCap_bounds : NumericBounds.Bounds holevoCap (18599194167930962391 / 50000000000000000000 : ℝ) (37198388335861924807 / 100000000000000000000 : ℝ) := v73_bound

abbrev honestEnergyA := v74

theorem honestEnergyA_bounds : NumericBounds.Bounds honestEnergyA (100099043949366116653 / 50000000000000000000 : ℝ) (50049521974683058327 / 25000000000000000000 : ℝ) := v74_bound

abbrev honestEnergyB := v75

theorem honestEnergyB_bounds : NumericBounds.Bounds honestEnergyB (81786531019720404139 / 50000000000000000000 : ℝ) (163573062039440808291 / 100000000000000000000 : ℝ) := v75_bound

abbrev statisticalFailure := v90

theorem statisticalFailure_bounds : NumericBounds.Bounds statisticalFailure (0 / 1 : ℝ) (41576450000001 / 50000000000000000000 : ℝ) := v90_bound

theorem reconstruction_strict : reconstruction < (30271 / 200000000 : ℝ) :=
  lt_of_le_of_lt reconstruction_bounds.2 (by norm_num)

theorem honestThreshold_strict : honestThreshold < (2958731967 / 250000000 : ℝ) :=
  lt_of_le_of_lt honestThreshold_bounds.2 (by norm_num)

theorem holevoCap_strict : holevoCap < (92995971 / 250000000 : ℝ) :=
  lt_of_le_of_lt holevoCap_bounds.2 (by norm_num)

theorem honestEnergyA_strict : honestEnergyA < (1001 / 500 : ℝ) :=
  lt_of_le_of_lt honestEnergyA_bounds.2 (by norm_num)

theorem honestEnergyB_strict : honestEnergyB < (409 / 250 : ℝ) :=
  lt_of_le_of_lt honestEnergyB_bounds.2 (by norm_num)

theorem statisticalFailure_strict : statisticalFailure < (13 / 15625000 : ℝ) :=
  lt_of_le_of_lt statisticalFailure_bounds.2 (by norm_num)

end CVQKD.HolevoScore.BenchmarkScalars
