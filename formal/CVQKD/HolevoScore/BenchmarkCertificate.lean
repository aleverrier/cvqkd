import CVQKD.HolevoScore.NumericBounds
import CVQKD.Holevo.Pilot.Parameters

/-! Generated proof data for the fixed honest-design tangent. The generator
supplies rational endpoints; every inequality is proved in Lean below. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
open scoped BigOperators
namespace CVQKD.HolevoScore.BenchmarkCertificate
open NumericBounds

def transmission0 : ℝ := JointHolevoPilot.transmission

theorem transmission0_bound : Bounds transmission0 (3154786722400966247 / 5000000000000000000 : ℝ) (1261914688960386499 / 2000000000000000000 : ℝ) := by
  dsimp [transmission0, Bounds]
  constructor
  · by_contra h
    have hp := pow_le_pow_left₀ JointHolevoPilot.transmission_pos.le (le_of_not_ge h) 5
    rw [JointHolevoPilot.transmission_fifth] at hp
    norm_num at hp
  · by_contra h
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1261914688960386499 / 2000000000000000000 : ℝ)) (le_of_not_ge h) 5
    rw [JointHolevoPilot.transmission_fifth] at hp
    norm_num at hp

def v1 : ℝ := (2 / 1 : ℝ)

theorem v1_bound : Bounds v1 (2 / 1 : ℝ) (2 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v1]

def v2 : ℝ := (201 / 200 : ℝ)

theorem v2_bound : Bounds v2 (201 / 200 : ℝ) (201 / 200 : ℝ) := by
  constructor <;> norm_num [Bounds, v2]

def v3 : ℝ := transmission0*v2

theorem v3_bound : Bounds v3 (15852803280064855391 / 25000000000000000000 : ℝ) (2536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.mul transmission0_bound v2_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v4 : ℝ := (1 / 1 : ℝ)

theorem v4_bound : Bounds v4 (1 / 1 : ℝ) (1 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v4]

def v5 : ℝ := v3+v4

theorem v5_bound : Bounds v5 (40852803280064855391 / 25000000000000000000 : ℝ) (6536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.add v3_bound v4_bound (by norm_num) (by norm_num)

def v6 : ℝ := transmission0*v1

theorem v6_bound : Bounds v6 (3154786722400966247 / 2500000000000000000 : ℝ) (1261914688960386499 / 1000000000000000000 : ℝ) := by
  exact NumericBounds.mul transmission0_bound v1_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v7 : ℝ := Real.sqrt v6

theorem v7_bound : Bounds v7 (112334976252295816239 / 100000000000000000000 : ℝ) (112334976252295816249 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v6_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v8 : ℝ := (0 / 1 : ℝ)

theorem v8_bound : Bounds v8 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v8]

def v9 : ℝ := v7*v7

theorem v9_bound : Bounds v9 (63095734448019324939 / 50000000000000000000 : ℝ) (63095734448019324951 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v7_bound v7_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v10 : ℝ := v8*v8

theorem v10_bound : Bounds v10 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v8_bound v8_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v11 : ℝ := v9+v10

theorem v11_bound : Bounds v11 (63095734448019324939 / 50000000000000000000 : ℝ) (63095734448019324951 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v9_bound v10_bound (by norm_num) (by norm_num)

def v12 : ℝ := v1*v5

theorem v12_bound : Bounds v12 (40852803280064855391 / 12500000000000000000 : ℝ) (6536448524810376863 / 2000000000000000000 : ℝ) := by
  exact NumericBounds.mul v1_bound v5_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v13 : ℝ := v12-v11

theorem v13_bound : Bounds v13 (100315478672240096613 / 50000000000000000000 : ℝ) (25078869668060024159 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.sub v12_bound v11_bound (by norm_num) (by norm_num)

def v14 : ℝ := v1+v5

theorem v14_bound : Bounds v14 (90852803280064855391 / 25000000000000000000 : ℝ) (14536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.add v1_bound v5_bound (by norm_num) (by norm_num)

def v15 : ℝ := v14-v4

theorem v15_bound : Bounds v15 (65852803280064855391 / 25000000000000000000 : ℝ) (10536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.sub v14_bound v4_bound (by norm_num) (by norm_num)

def v16 : ℝ := v15*v15

theorem v16_bound : Bounds v16 (693854671974867292321 / 100000000000000000000 : ℝ) (34692733598743364619 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.mul v15_bound v15_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v17 : ℝ := (4 / 1 : ℝ)

theorem v17_bound : Bounds v17 (4 / 1 : ℝ) (4 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v17]

def v18 : ℝ := v11*v17

theorem v18_bound : Bounds v18 (63095734448019324939 / 12500000000000000000 : ℝ) (63095734448019324951 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.mul v11_bound v17_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v19 : ℝ := v16-v18

theorem v19_bound : Bounds v19 (189088796390712692713 / 100000000000000000000 : ℝ) (47272199097678173217 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v16_bound v18_bound (by norm_num) (by norm_num)

def v20 : ℝ := Real.sqrt v19

theorem v20_bound : Bounds v20 (68754780995708344397 / 50000000000000000000 : ℝ) (137509561991416688851 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sqrt v19_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v21 : ℝ := v20+v1

theorem v21_bound : Bounds v21 (168754780995708344397 / 50000000000000000000 : ℝ) (337509561991416688851 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v20_bound v1_bound (by norm_num) (by norm_num)

def v22 : ℝ := v21-v5

theorem v22_bound : Bounds v22 (174098348871157267219 / 100000000000000000000 : ℝ) (174098348871157267287 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v21_bound v5_bound (by norm_num) (by norm_num)

def v23 : ℝ := v22-v4

theorem v23_bound : Bounds v23 (74098348871157267219 / 100000000000000000000 : ℝ) (74098348871157267287 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v22_bound v4_bound (by norm_num) (by norm_num)

def v24 : ℝ := 1/v1

theorem v24_bound : Bounds v24 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v25 : ℝ := v23*v24

theorem v25_bound : Bounds v25 (37049174435578633609 / 100000000000000000000 : ℝ) (9262293608894658411 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.mul v23_bound v24_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v26 : ℝ := v20-v1

theorem v26_bound : Bounds v26 (-31245219004291655603 / 50000000000000000000 : ℝ) (-62490438008583311149 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v20_bound v1_bound (by norm_num) (by norm_num)

def v27 : ℝ := v26+v5

theorem v27_bound : Bounds v27 (50460387555838055179 / 50000000000000000000 : ℝ) (50460387555838055213 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v26_bound v5_bound (by norm_num) (by norm_num)

def v28 : ℝ := v27-v4

theorem v28_bound : Bounds v28 (460387555838055179 / 50000000000000000000 : ℝ) (460387555838055213 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.sub v27_bound v4_bound (by norm_num) (by norm_num)

def v29 : ℝ := 1/v1

theorem v29_bound : Bounds v29 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v30 : ℝ := v28*v29

theorem v30_bound : Bounds v30 (460387555838055179 / 100000000000000000000 : ℝ) (460387555838055213 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v28_bound v29_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v31 : ℝ := 1/v5

theorem v31_bound : Bounds v31 (611953109523805279 / 1000000000000000000 : ℝ) (12239062190476105581 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v5_bound (by norm_num) (by norm_num) (by norm_num)

def v32 : ℝ := v13*v31

theorem v32_bound : Bounds v32 (122776738213692592821 / 100000000000000000000 : ℝ) (6138836910684629643 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.mul v13_bound v31_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v33 : ℝ := v32-v4

theorem v33_bound : Bounds v33 (22776738213692592821 / 100000000000000000000 : ℝ) (1138836910684629643 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.sub v32_bound v4_bound (by norm_num) (by norm_num)

def v34 : ℝ := v25+v4

theorem v34_bound : Bounds v34 (137049174435578633609 / 100000000000000000000 : ℝ) (34262293608894658411 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v25_bound v4_bound (by norm_num) (by norm_num)

def log35 : ℝ := Real.log (137049174435578633609 / 100000000000000000000 : ℝ)

theorem log35_bound : Bounds log35 (787924032308400279 / 2500000000000000000 : ℝ) (31516961292336011161 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (37049174435578633609 / 237049174435578633609 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def log36 : ℝ := Real.log (34262293608894658411 / 25000000000000000000 : ℝ)

theorem log36_bound : Bounds log36 (15758480646168005593 / 50000000000000000000 : ℝ) (31516961292336011187 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (9262293608894658411 / 59262293608894658411 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v37 : ℝ := Real.log v34

theorem v37_bound : Bounds v37 (787924032308400279 / 2500000000000000000 : ℝ) (31516961292336011187 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.log v34_bound (by norm_num) log35_bound.1 log36_bound.2

def log38 : ℝ := Real.log (37049174435578633609 / 25000000000000000000 : ℝ)

theorem log38_bound : Bounds log38 (4917128052313939619 / 12500000000000000000 : ℝ) (39337024418511516953 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (12049174435578633609 / 62049174435578633609 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v39 : ℝ := (-2 / 1 : ℝ)

theorem v39_bound : Bounds v39 (-2 / 1 : ℝ) (-2 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v39]

def log40 : ℝ := Real.log (2 / 1 : ℝ)

theorem log40_bound : Bounds log40 (69314718055994530941 / 100000000000000000000 : ℝ) (17328679513998632737 / 25000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (1 / 3 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v41 : ℝ := v39*log40

theorem v41_bound : Bounds v41 (-17328679513998632737 / 12500000000000000000 : ℝ) (-69314718055994530941 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v39_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v42 : ℝ := v41+log38

theorem v42_bound : Bounds v42 (-6205775730842346559 / 6250000000000000000 : ℝ) (-99292411693477544929 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v41_bound log38_bound (by norm_num) (by norm_num)

def log43 : ℝ := Real.log (37049174435578633609 / 100000000000000000000 : ℝ)

theorem log43_bound : Bounds log43 (-6205775730842346559 / 6250000000000000000 : ℝ) (-99292411693477544929 / 100000000000000000000 : ℝ) := by
  change Bounds (Real.log (37049174435578633609 / 100000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (37049174435578633609 / 25000000000000000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num)]
  convert v42_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42]

def log44 : ℝ := Real.log (9262293608894658411 / 6250000000000000000 : ℝ)

theorem log44_bound : Bounds log44 (39337024418511517047 / 100000000000000000000 : ℝ) (4917128052313939631 / 12500000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (3012293608894658411 / 15512293608894658411 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v45 : ℝ := v39*log40

theorem v45_bound : Bounds v45 (-17328679513998632737 / 12500000000000000000 : ℝ) (-69314718055994530941 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v39_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v46 : ℝ := v45+log44

theorem v46_bound : Bounds v46 (-99292411693477544849 / 100000000000000000000 : ℝ) (-49646205846738772417 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v45_bound log44_bound (by norm_num) (by norm_num)

def log47 : ℝ := Real.log (9262293608894658411 / 25000000000000000000 : ℝ)

theorem log47_bound : Bounds log47 (-99292411693477544849 / 100000000000000000000 : ℝ) (-49646205846738772417 / 50000000000000000000 : ℝ) := by
  change Bounds (Real.log (9262293608894658411 / 25000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (9262293608894658411 / 6250000000000000000 : ℝ)) (-2 : ℤ) (by norm_num) (by norm_num)]
  convert v46_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42, log43, log44, v45, v46]

def v48 : ℝ := Real.log v25

theorem v48_bound : Bounds v48 (-6205775730842346559 / 6250000000000000000 : ℝ) (-49646205846738772417 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.log v25_bound (by norm_num) log43_bound.1 log47_bound.2

def v49 : ℝ := v37-v48

theorem v49_bound : Bounds v49 (65404686492906777997 / 50000000000000000000 : ℝ) (130809372985813556131 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v37_bound v48_bound (by norm_num) (by norm_num)

def v50 : ℝ := v30+v4

theorem v50_bound : Bounds v50 (100460387555838055179 / 100000000000000000000 : ℝ) (100460387555838055213 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v30_bound v4_bound (by norm_num) (by norm_num)

def log51 : ℝ := Real.log (100460387555838055179 / 100000000000000000000 : ℝ)

theorem log51_bound : Bounds log51 (45933101388092597 / 10000000000000000000 : ℝ) (459331013880925971 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (460387555838055179 / 200460387555838055179 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def log52 : ℝ := Real.log (100460387555838055213 / 100000000000000000000 : ℝ)

theorem log52_bound : Bounds log52 (114832753470231501 / 25000000000000000000 : ℝ) (91866202776185201 / 20000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (460387555838055213 / 200460387555838055213 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v53 : ℝ := Real.log v50

theorem v53_bound : Bounds v53 (45933101388092597 / 10000000000000000000 : ℝ) (91866202776185201 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.log v50_bound (by norm_num) log51_bound.1 log52_bound.2

def log54 : ℝ := Real.log (460387555838055179 / 390625000000000000 : ℝ)

theorem log54_bound : Bounds log54 (16432062696930182097 / 100000000000000000000 : ℝ) (8216031348465091049 / 50000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (69762555838055179 / 851012555838055179 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v55 : ℝ := (-8 / 1 : ℝ)

theorem v55_bound : Bounds v55 (-8 / 1 : ℝ) (-8 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v55]

def v56 : ℝ := v55*log40

theorem v56_bound : Bounds v56 (-17328679513998632737 / 3125000000000000000 : ℝ) (-69314718055994530941 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.mul v55_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v57 : ℝ := v56+log54

theorem v57_bound : Bounds v57 (-538085681751026065487 / 100000000000000000000 : ℝ) (-53808568175102606543 / 10000000000000000000 : ℝ) := by
  exact NumericBounds.add v56_bound log54_bound (by norm_num) (by norm_num)

def log58 : ℝ := Real.log (460387555838055179 / 100000000000000000000 : ℝ)

theorem log58_bound : Bounds log58 (-538085681751026065487 / 100000000000000000000 : ℝ) (-53808568175102606543 / 10000000000000000000 : ℝ) := by
  change Bounds (Real.log (460387555838055179 / 100000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (460387555838055179 / 390625000000000000 : ℝ)) (-8 : ℤ) (by norm_num) (by norm_num)]
  convert v57_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42, log43, log44, v45, v46, log47, v48, v49, v50, log51, log52, v53, log54, v55, v56, v57]

def log59 : ℝ := Real.log (460387555838055213 / 390625000000000000 : ℝ)

theorem log59_bound : Bounds log59 (8216031348465094741 / 50000000000000000000 : ℝ) (16432062696930189483 / 100000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (69762555838055213 / 851012555838055213 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v60 : ℝ := v55*log40

theorem v60_bound : Bounds v60 (-17328679513998632737 / 3125000000000000000 : ℝ) (-69314718055994530941 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.mul v55_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v61 : ℝ := v60+log59

theorem v61_bound : Bounds v61 (-269042840875513029051 / 50000000000000000000 : ℝ) (-107617136350205211609 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.add v60_bound log59_bound (by norm_num) (by norm_num)

def log62 : ℝ := Real.log (460387555838055213 / 100000000000000000000 : ℝ)

theorem log62_bound : Bounds log62 (-269042840875513029051 / 50000000000000000000 : ℝ) (-107617136350205211609 / 20000000000000000000 : ℝ) := by
  change Bounds (Real.log (460387555838055213 / 100000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (460387555838055213 / 390625000000000000 : ℝ)) (-8 : ℤ) (by norm_num) (by norm_num)]
  convert v61_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42, log43, log44, v45, v46, log47, v48, v49, v50, log51, log52, v53, log54, v55, v56, v57, log58, log59, v60, v61]

def v63 : ℝ := Real.log v30

theorem v63_bound : Bounds v63 (-538085681751026065487 / 100000000000000000000 : ℝ) (-107617136350205211609 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.log v30_bound (by norm_num) log58_bound.1 log62_bound.2

def v64 : ℝ := v53-v63

theorem v64_bound : Bounds v64 (107709002552981396803 / 20000000000000000000 : ℝ) (134636253191226747873 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v53_bound v63_bound (by norm_num) (by norm_num)

def v65 : ℝ := v33+v4

theorem v65_bound : Bounds v65 (122776738213692592821 / 100000000000000000000 : ℝ) (6138836910684629643 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.add v33_bound v4_bound (by norm_num) (by norm_num)

def log66 : ℝ := Real.log (122776738213692592821 / 100000000000000000000 : ℝ)

theorem log66_bound : Bounds log66 (20519738355389898667 / 100000000000000000000 : ℝ) (5129934588847474667 / 25000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (22776738213692592821 / 222776738213692592821 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def log67 : ℝ := Real.log (6138836910684629643 / 5000000000000000000 : ℝ)

theorem log67_bound : Bounds log67 (20519738355389898699 / 100000000000000000000 : ℝ) (205197383553898987 / 1000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (1138836910684629643 / 11138836910684629643 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v68 : ℝ := Real.log v65

theorem v68_bound : Bounds v68 (20519738355389898667 / 100000000000000000000 : ℝ) (205197383553898987 / 1000000000000000000 : ℝ) := by
  exact NumericBounds.log v65_bound (by norm_num) log66_bound.1 log67_bound.2

def log69 : ℝ := Real.log (22776738213692592821 / 12500000000000000000 : ℝ)

theorem log69_bound : Bounds log69 (60001111705356252371 / 100000000000000000000 : ℝ) (15000277926339063093 / 25000000000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (10276738213692592821 / 35276738213692592821 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v70 : ℝ := (-3 / 1 : ℝ)

theorem v70_bound : Bounds v70 (-3 / 1 : ℝ) (-3 / 1 : ℝ) := by
  constructor <;> norm_num [Bounds, v70]

def v71 : ℝ := v70*log40

theorem v71_bound : Bounds v71 (-51986038541995898211 / 25000000000000000000 : ℝ) (-207944154167983592823 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v70_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v72 : ℝ := v71+log69

theorem v72_bound : Bounds v72 (-147943042462627340473 / 100000000000000000000 : ℝ) (-147943042462627340451 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v71_bound log69_bound (by norm_num) (by norm_num)

def log73 : ℝ := Real.log (22776738213692592821 / 100000000000000000000 : ℝ)

theorem log73_bound : Bounds log73 (-147943042462627340473 / 100000000000000000000 : ℝ) (-147943042462627340451 / 100000000000000000000 : ℝ) := by
  change Bounds (Real.log (22776738213692592821 / 100000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (22776738213692592821 / 12500000000000000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num)]
  convert v72_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42, log43, log44, v45, v46, log47, v48, v49, v50, log51, log52, v53, log54, v55, v56, v57, log58, log59, v60, v61, log62, v63, v64, v65, log66, log67, v68, log69, v70, v71, v72]

def log74 : ℝ := Real.log (1138836910684629643 / 625000000000000000 : ℝ)

theorem log74_bound : Bounds log74 (60001111705356252543 / 100000000000000000000 : ℝ) (468758685198095723 / 781250000000000000 : ℝ) := by
  apply NumericBounds.log_series (z := (513836910684629643 / 1763836910684629643 : ℝ)) 20
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

def v75 : ℝ := v70*log40

theorem v75_bound : Bounds v75 (-51986038541995898211 / 25000000000000000000 : ℝ) (-207944154167983592823 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v70_bound log40_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v76 : ℝ := v75+log74

theorem v76_bound : Bounds v76 (-147943042462627340301 / 100000000000000000000 : ℝ) (-147943042462627340279 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v75_bound log74_bound (by norm_num) (by norm_num)

def log77 : ℝ := Real.log (1138836910684629643 / 5000000000000000000 : ℝ)

theorem log77_bound : Bounds log77 (-147943042462627340301 / 100000000000000000000 : ℝ) (-147943042462627340279 / 100000000000000000000 : ℝ) := by
  change Bounds (Real.log (1138836910684629643 / 5000000000000000000 : ℝ)) _ _
  rw [NumericBounds.log_normalize (y := (1138836910684629643 / 625000000000000000 : ℝ)) (-3 : ℤ) (by norm_num) (by norm_num)]
  convert v76_bound using 1
  norm_num [transmission0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, log35, log36, v37, log38, v39, log40, v41, v42, log43, log44, v45, v46, log47, v48, v49, v50, log51, log52, v53, log54, v55, v56, v57, log58, log59, v60, v61, log62, v63, v64, v65, log66, log67, v68, log69, v70, v71, v72, log73, log74, v75, v76]

def v78 : ℝ := Real.log v33

theorem v78_bound : Bounds v78 (-147943042462627340473 / 100000000000000000000 : ℝ) (-147943042462627340279 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.log v33_bound (by norm_num) log73_bound.1 log77_bound.2

def v79 : ℝ := v68-v78

theorem v79_bound : Bounds v79 (84231390409008619473 / 50000000000000000000 : ℝ) (168462780818017239173 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v68_bound v78_bound (by norm_num) (by norm_num)

def v80 : ℝ := v1+v5

theorem v80_bound : Bounds v80 (90852803280064855391 / 25000000000000000000 : ℝ) (14536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.add v1_bound v5_bound (by norm_num) (by norm_num)

def v81 : ℝ := v80-v4

theorem v81_bound : Bounds v81 (65852803280064855391 / 25000000000000000000 : ℝ) (10536448524810376863 / 4000000000000000000 : ℝ) := by
  exact NumericBounds.sub v80_bound v4_bound (by norm_num) (by norm_num)

def v82 : ℝ := 1/v20

theorem v82_bound : Bounds v82 (36361107748362246267 / 50000000000000000000 : ℝ) (14544443099344898513 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v20_bound (by norm_num) (by norm_num) (by norm_num)

def v83 : ℝ := v81*v82

theorem v83_bound : Bounds v83 (47889617511962819189 / 25000000000000000000 : ℝ) (191558470047851276847 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v81_bound v82_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v84 : ℝ := v83+v4

theorem v84_bound : Bounds v84 (72889617511962819189 / 25000000000000000000 : ℝ) (291558470047851276847 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v83_bound v4_bound (by norm_num) (by norm_num)

def v85 : ℝ := v49*v84

theorem v85_bound : Bounds v85 (190692903278312637999 / 50000000000000000000 : ℝ) (190692903278312638259 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v49_bound v84_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v86 : ℝ := 1/v1

theorem v86_bound : Bounds v86 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v87 : ℝ := v85*v86

theorem v87_bound : Bounds v87 (190692903278312637999 / 100000000000000000000 : ℝ) (190692903278312638259 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v85_bound v86_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v88 : ℝ := v83-v4

theorem v88_bound : Bounds v88 (22889617511962819189 / 25000000000000000000 : ℝ) (91558470047851276847 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v83_bound v4_bound (by norm_num) (by norm_num)

def v89 : ℝ := v64*v88

theorem v89_bound : Bounds v89 (493083574206554196001 / 100000000000000000000 : ℝ) (493083574206554203337 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v64_bound v88_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v90 : ℝ := 1/v1

theorem v90_bound : Bounds v90 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v91 : ℝ := v89*v90

theorem v91_bound : Bounds v91 (123270893551638549 / 50000000000000000 : ℝ) (246541787103277101669 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v89_bound v90_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v92 : ℝ := v87+v91

theorem v92_bound : Bounds v92 (437234690381589735999 / 100000000000000000000 : ℝ) (54654336297698717491 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.add v87_bound v91_bound (by norm_num) (by norm_num)

def v93 : ℝ := v92-v79

theorem v93_bound : Bounds v93 (134385954781786248413 / 50000000000000000000 : ℝ) (134385954781786250491 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.sub v92_bound v79_bound (by norm_num) (by norm_num)

def v94 : ℝ := 1/log40

theorem v94_bound : Bounds v94 (72134752044448170361 / 50000000000000000000 : ℝ) (72134752044448170369 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.inv log40_bound (by norm_num) (by norm_num) (by norm_num)

def v95 : ℝ := v93*v94

theorem v95_bound : Bounds v95 (387755901057622998341 / 100000000000000000000 : ℝ) (387755901057623004381 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v93_bound v94_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v96 : ℝ := v83-v4

theorem v96_bound : Bounds v96 (22889617511962819189 / 25000000000000000000 : ℝ) (91558470047851276847 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v83_bound v4_bound (by norm_num) (by norm_num)

def v97 : ℝ := v49*v96

theorem v97_bound : Bounds v97 (11976706058499816401 / 10000000000000000000 : ℝ) (3742720643281192633 / 3125000000000000000 : ℝ) := by
  exact NumericBounds.mul v49_bound v96_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v98 : ℝ := 1/v1

theorem v98_bound : Bounds v98 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v99 : ℝ := v97*v98

theorem v99_bound : Bounds v99 (11976706058499816401 / 20000000000000000000 : ℝ) (3742720643281192633 / 6250000000000000000 : ℝ) := by
  exact NumericBounds.mul v97_bound v98_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v100 : ℝ := v83+v4

theorem v100_bound : Bounds v100 (72889617511962819189 / 25000000000000000000 : ℝ) (291558470047851276847 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v83_bound v4_bound (by norm_num) (by norm_num)

def v101 : ℝ := v64*v100

theorem v101_bound : Bounds v101 (1570173599736368164031 / 100000000000000000000 : ℝ) (1570173599736368186321 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v64_bound v100_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v102 : ℝ := 1/v1

theorem v102_bound : Bounds v102 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v103 : ℝ := v101*v102

theorem v103_bound : Bounds v103 (157017359973636816403 / 20000000000000000000 : ℝ) (785086799868184093161 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v101_bound v102_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v104 : ℝ := v99+v103

theorem v104_bound : Bounds v104 (42248516508034158201 / 5000000000000000000 : ℝ) (844970330160683175289 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v99_bound v103_bound (by norm_num) (by norm_num)

def v105 : ℝ := v79*v11

theorem v105_bound : Bounds v105 (212585657657369989107 / 100000000000000000000 : ℝ) (42517131531473997887 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.mul v79_bound v11_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v106 : ℝ := v5*v5

theorem v106_bound : Bounds v106 (267032245734348449193 / 100000000000000000000 : ℝ) (26703224573434844923 / 10000000000000000000 : ℝ) := by
  exact NumericBounds.mul v5_bound v5_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v107 : ℝ := 1/v106

theorem v107_bound : Bounds v107 (18724330412792720963 / 50000000000000000000 : ℝ) (9362165206396360483 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.inv v106_bound (by norm_num) (by norm_num) (by norm_num)

def v108 : ℝ := v105*v107

theorem v108_bound : Bounds v108 (19902620474987173351 / 25000000000000000000 : ℝ) (79610481899948693541 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v105_bound v107_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v109 : ℝ := v104-v108

theorem v109_bound : Bounds v109 (765359848260734470479 / 100000000000000000000 : ℝ) (153071969652146896377 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.sub v104_bound v108_bound (by norm_num) (by norm_num)

def v110 : ℝ := 1/log40

theorem v110_bound : Bounds v110 (72134752044448170361 / 50000000000000000000 : ℝ) (72134752044448170369 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.inv log40_bound (by norm_num) (by norm_num) (by norm_num)

def v111 : ℝ := v109*v110

theorem v111_bound : Bounds v111 (69011303598830696611 / 6250000000000000000 : ℝ) (220836171516258232471 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.mul v109_bound v110_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v112 : ℝ := v7*v39

theorem v112_bound : Bounds v112 (-112334976252295816249 / 50000000000000000000 : ℝ) (-112334976252295816239 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v7_bound v39_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v113 : ℝ := v49+v64

theorem v113_bound : Bounds v113 (669354385750720540009 / 100000000000000000000 : ℝ) (669354385750720547623 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v49_bound v64_bound (by norm_num) (by norm_num)

def v114 : ℝ := v112*v113

theorem v114_bound : Bounds v114 (-46994943142298278633 / 3125000000000000000 : ℝ) (-300767636110708979803 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.mul v112_bound v113_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v115 : ℝ := 1/v20

theorem v115_bound : Bounds v115 (36361107748362246267 / 50000000000000000000 : ℝ) (14544443099344898513 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v20_bound (by norm_num) (by norm_num) (by norm_num)

def v116 : ℝ := v114*v115

theorem v116_bound : Bounds v116 (-43744977695366787819 / 4000000000000000000 : ℝ) (-109362444238416968247 / 10000000000000000000 : ℝ) := by
  exact NumericBounds.mul v114_bound v115_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v117 : ℝ := v7*v1

theorem v117_bound : Bounds v117 (112334976252295816239 / 50000000000000000000 : ℝ) (112334976252295816249 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v7_bound v1_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v118 : ℝ := v117*v79

theorem v118_bound : Bounds v118 (378485249651753633939 / 100000000000000000000 : ℝ) (378485249651753634483 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v117_bound v79_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v119 : ℝ := 1/v5

theorem v119_bound : Bounds v119 (611953109523805279 / 1000000000000000000 : ℝ) (12239062190476105581 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v5_bound (by norm_num) (by norm_num) (by norm_num)

def v120 : ℝ := v118*v119

theorem v120_bound : Bounds v120 (115807612716642187691 / 50000000000000000000 : ℝ) (46323045086656875147 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.mul v118_bound v119_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v121 : ℝ := v116+v120

theorem v121_bound : Bounds v121 (-862009216950885320093 / 100000000000000000000 : ℝ) (-172401843390177061347 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.add v116_bound v120_bound (by norm_num) (by norm_num)

def v122 : ℝ := 1/log40

theorem v122_bound : Bounds v122 (72134752044448170361 / 50000000000000000000 : ℝ) (72134752044448170369 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.inv log40_bound (by norm_num) (by norm_num) (by norm_num)

def v123 : ℝ := v121*v122

theorem v123_bound : Bounds v123 (-1243616422495620825601 / 100000000000000000000 : ℝ) (-1243616422495620806191 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v121_bound v122_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v124 : ℝ := v8*v39

theorem v124_bound : Bounds v124 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v8_bound v39_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v125 : ℝ := v49+v64

theorem v125_bound : Bounds v125 (669354385750720540009 / 100000000000000000000 : ℝ) (669354385750720547623 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v49_bound v64_bound (by norm_num) (by norm_num)

def v126 : ℝ := v124*v125

theorem v126_bound : Bounds v126 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v124_bound v125_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v127 : ℝ := 1/v20

theorem v127_bound : Bounds v127 (36361107748362246267 / 50000000000000000000 : ℝ) (14544443099344898513 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v20_bound (by norm_num) (by norm_num) (by norm_num)

def v128 : ℝ := v126*v127

theorem v128_bound : Bounds v128 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v126_bound v127_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v129 : ℝ := v8*v1

theorem v129_bound : Bounds v129 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v8_bound v1_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v130 : ℝ := v129*v79

theorem v130_bound : Bounds v130 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v129_bound v79_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v131 : ℝ := 1/v5

theorem v131_bound : Bounds v131 (611953109523805279 / 1000000000000000000 : ℝ) (12239062190476105581 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.inv v5_bound (by norm_num) (by norm_num) (by norm_num)

def v132 : ℝ := v130*v131

theorem v132_bound : Bounds v132 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v130_bound v131_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v133 : ℝ := v128+v132

theorem v133_bound : Bounds v133 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.add v128_bound v132_bound (by norm_num) (by norm_num)

def v134 : ℝ := 1/log40

theorem v134_bound : Bounds v134 (72134752044448170361 / 50000000000000000000 : ℝ) (72134752044448170369 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.inv log40_bound (by norm_num) (by norm_num) (by norm_num)

def v135 : ℝ := v133*v134

theorem v135_bound : Bounds v135 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v133_bound v134_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v136 : ℝ := v25+v4

theorem v136_bound : Bounds v136 (137049174435578633609 / 100000000000000000000 : ℝ) (34262293608894658411 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v25_bound v4_bound (by norm_num) (by norm_num)

def v137 : ℝ := v25+v4

theorem v137_bound : Bounds v137 (137049174435578633609 / 100000000000000000000 : ℝ) (34262293608894658411 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.add v25_bound v4_bound (by norm_num) (by norm_num)

def v138 : ℝ := Real.log v137

theorem v138_bound : Bounds v138 (787924032308400279 / 2500000000000000000 : ℝ) (31516961292336011187 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.log v137_bound (by norm_num) log35_bound.1 log36_bound.2

def v139 : ℝ := v136*v138

theorem v139_bound : Bounds v139 (43193735258327377951 / 100000000000000000000 : ℝ) (21596867629163689 / 50000000000000000 : ℝ) := by
  exact NumericBounds.mul v136_bound v138_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v140 : ℝ := Real.log v25

theorem v140_bound : Bounds v140 (-6205775730842346559 / 6250000000000000000 : ℝ) (-49646205846738772417 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.log v25_bound (by norm_num) log43_bound.1 log47_bound.2

def v141 : ℝ := v25*v140

theorem v141_bound : Bounds v141 (-9196754702402343111 / 25000000000000000000 : ℝ) (-2299188675600585773 / 6250000000000000000 : ℝ) := by
  exact NumericBounds.mul v25_bound v140_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v142 : ℝ := v139-v141

theorem v142_bound : Bounds v142 (79980754067936750319 / 100000000000000000000 : ℝ) (19995188516984187611 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v139_bound v141_bound (by norm_num) (by norm_num)

def v143 : ℝ := v30+v4

theorem v143_bound : Bounds v143 (100460387555838055179 / 100000000000000000000 : ℝ) (100460387555838055213 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v30_bound v4_bound (by norm_num) (by norm_num)

def v144 : ℝ := v30+v4

theorem v144_bound : Bounds v144 (100460387555838055179 / 100000000000000000000 : ℝ) (100460387555838055213 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.add v30_bound v4_bound (by norm_num) (by norm_num)

def v145 : ℝ := Real.log v144

theorem v145_bound : Bounds v145 (45933101388092597 / 10000000000000000000 : ℝ) (91866202776185201 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.log v144_bound (by norm_num) log51_bound.1 log52_bound.2

def v146 : ℝ := v143*v145

theorem v146_bound : Bounds v146 (461445716708938523 / 100000000000000000000 : ℝ) (461445716708938559 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v143_bound v145_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v147 : ℝ := Real.log v30

theorem v147_bound : Bounds v147 (-538085681751026065487 / 100000000000000000000 : ℝ) (-107617136350205211609 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.log v30_bound (by norm_num) log58_bound.1 log62_bound.2

def v148 : ℝ := v30*v147

theorem v148_bound : Bounds v148 (-2477279518528085197 / 100000000000000000000 : ℝ) (-2477279518528084979 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v30_bound v147_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v149 : ℝ := v146-v148

theorem v149_bound : Bounds v149 (1469362617618511751 / 50000000000000000000 : ℝ) (734681308809255939 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v146_bound v148_bound (by norm_num) (by norm_num)

def v150 : ℝ := v142+v149

theorem v150_bound : Bounds v150 (82919479303173773821 / 100000000000000000000 : ℝ) (414597396515868871 / 500000000000000000 : ℝ) := by
  exact NumericBounds.add v142_bound v149_bound (by norm_num) (by norm_num)

def v151 : ℝ := v33+v4

theorem v151_bound : Bounds v151 (122776738213692592821 / 100000000000000000000 : ℝ) (6138836910684629643 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.add v33_bound v4_bound (by norm_num) (by norm_num)

def v152 : ℝ := v33+v4

theorem v152_bound : Bounds v152 (122776738213692592821 / 100000000000000000000 : ℝ) (6138836910684629643 / 5000000000000000000 : ℝ) := by
  exact NumericBounds.add v33_bound v4_bound (by norm_num) (by norm_num)

def v153 : ℝ := Real.log v152

theorem v153_bound : Bounds v153 (20519738355389898667 / 100000000000000000000 : ℝ) (205197383553898987 / 1000000000000000000 : ℝ) := by
  exact NumericBounds.log v152_bound (by norm_num) log66_bound.1 log67_bound.2

def v154 : ℝ := v151*v153

theorem v154_bound : Bounds v154 (196823948771341607 / 781250000000000000 : ℝ) (12596732721365862873 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v151_bound v153_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v155 : ℝ := Real.log v33

theorem v155_bound : Bounds v155 (-147943042462627340473 / 100000000000000000000 : ℝ) (-147943042462627340279 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.log v33_bound (by norm_num) log73_bound.1 log77_bound.2

def v156 : ℝ := v33*v155

theorem v156_bound : Bounds v156 (-33696599487084700651 / 100000000000000000000 : ℝ) (-8424149871771175137 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.mul v33_bound v155_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v157 : ℝ := v154-v156

theorem v157_bound : Bounds v157 (14722516232454106561 / 25000000000000000000 : ℝ) (58890064929816426397 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v154_bound v156_bound (by norm_num) (by norm_num)

def v158 : ℝ := v150-v157

theorem v158_bound : Bounds v158 (750919199167417107 / 3125000000000000000 : ℝ) (6007353593339336989 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v150_bound v157_bound (by norm_num) (by norm_num)

def v159 : ℝ := 1/log40

theorem v159_bound : Bounds v159 (72134752044448170361 / 50000000000000000000 : ℝ) (72134752044448170369 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.inv log40_bound (by norm_num) (by norm_num) (by norm_num)

def v160 : ℝ := v158*v159

theorem v160_bound : Bounds v160 (34667116951908623351 / 100000000000000000000 : ℝ) (34667116951908624123 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v158_bound v159_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v161 : ℝ := v95*v1

theorem v161_bound : Bounds v161 (387755901057622998341 / 50000000000000000000 : ℝ) (387755901057623004381 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.mul v95_bound v1_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v162 : ℝ := v111*v5

theorem v162_bound : Bounds v162 (1804355334415271834721 / 100000000000000000000 : ℝ) (112772208400954491371 / 6250000000000000000 : ℝ) := by
  exact NumericBounds.mul v111_bound v5_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v163 : ℝ := v161+v162

theorem v163_bound : Bounds v163 (2579867136530517831403 / 100000000000000000000 : ℝ) (1289933568265258935349 / 50000000000000000000 : ℝ) := by
  exact NumericBounds.add v161_bound v162_bound (by norm_num) (by norm_num)

def v164 : ℝ := v123*v7

theorem v164_bound : Bounds v164 (-87313513305006653727 / 6250000000000000000 : ℝ) (-1397016212880106437703 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v123_bound v7_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v165 : ℝ := v163+v164

theorem v165_bound : Bounds v165 (1182850923650411371771 / 100000000000000000000 : ℝ) (236570184730082286599 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.add v163_bound v164_bound (by norm_num) (by norm_num)

def v166 : ℝ := v135*v8

theorem v166_bound : Bounds v166 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v135_bound v8_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v167 : ℝ := v165+v166

theorem v167_bound : Bounds v167 (1182850923650411371771 / 100000000000000000000 : ℝ) (236570184730082286599 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.add v165_bound v166_bound (by norm_num) (by norm_num)

def v168 : ℝ := v160-v167

theorem v168_bound : Bounds v168 (-287045951674625702411 / 25000000000000000000 : ℝ) (-2242546497458013179 / 195312500000000000 : ℝ) := by
  exact NumericBounds.sub v160_bound v167_bound (by norm_num) (by norm_num)

def v169 : ℝ := (3877561 / 1000000 : ℝ)

theorem v169_bound : Bounds v169 (3877561 / 1000000 : ℝ) (3877561 / 1000000 : ℝ) := by
  constructor <;> norm_num [Bounds, v169]

def v170 : ℝ := (1104181 / 100000 : ℝ)

theorem v170_bound : Bounds v170 (1104181 / 100000 : ℝ) (1104181 / 100000 : ℝ) := by
  constructor <;> norm_num [Bounds, v170]

def v171 : ℝ := (-3109041 / 250000 : ℝ)

theorem v171_bound : Bounds v171 (-3109041 / 250000 : ℝ) (-3109041 / 250000 : ℝ) := by
  constructor <;> norm_num [Bounds, v171]

def v172 : ℝ := v169-v95

theorem v172_bound : Bounds v172 (198942376995619 / 100000000000000000000 : ℝ) (198942377001659 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v169_bound v95_bound (by norm_num) (by norm_num)

def v173 : ℝ := v170-v111

theorem v173_bound : Bounds v173 (28483741767529 / 20000000000000000000 : ℝ) (8901169303389 / 6250000000000000000 : ℝ) := by
  exact NumericBounds.sub v170_bound v111_bound (by norm_num) (by norm_num)

def v174 : ℝ := v171-v123

theorem v174_bound : Bounds v174 (22495620806191 / 100000000000000000000 : ℝ) (22495620825601 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v171_bound v123_bound (by norm_num) (by norm_num)

def v175 : ℝ := 1/v1

theorem v175_bound : Bounds v175 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v176 : ℝ := v174*v175

theorem v176_bound : Bounds v176 (2249562080619 / 20000000000000000000 : ℝ) (11247810412801 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v174_bound v175_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v177 : ℝ := v8-v135

theorem v177_bound : Bounds v177 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.sub v8_bound v135_bound (by norm_num) (by norm_num)

def v178 : ℝ := 1/v1

theorem v178_bound : Bounds v178 (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact NumericBounds.inv v1_bound (by norm_num) (by norm_num) (by norm_num)

def v179 : ℝ := v177*v178

theorem v179_bound : Bounds v179 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v177_bound v178_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v180 : ℝ := v172*v173

theorem v180_bound : Bounds v180 (70832791 / 25000000000000000000 : ℝ) (56666233 / 20000000000000000000 : ℝ) := by
  exact NumericBounds.mul v172_bound v173_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v181 : ℝ := v176*v176

theorem v181_bound : Bounds v181 (316283 / 25000000000000000000 : ℝ) (1265133 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.mul v176_bound v176_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v182 : ℝ := v180-v181

theorem v182_bound : Bounds v182 (282066031 / 100000000000000000000 : ℝ) (282066033 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v180_bound v181_bound (by norm_num) (by norm_num)

def v183 : ℝ := v179*v179

theorem v183_bound : Bounds v183 (0 / 1 : ℝ) (0 / 1 : ℝ) := by
  exact NumericBounds.mul v179_bound v179_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def v184 : ℝ := v182-v183

theorem v184_bound : Bounds v184 (282066031 / 100000000000000000000 : ℝ) (282066033 / 100000000000000000000 : ℝ) := by
  exact NumericBounds.sub v182_bound v183_bound (by norm_num) (by norm_num)

def v185 : ℝ := (-5740919 / 500000 : ℝ)

theorem v185_bound : Bounds v185 (-5740919 / 500000 : ℝ) (-5740919 / 500000 : ℝ) := by
  constructor <;> norm_num [Bounds, v185]

def v186 : ℝ := v185-v168

theorem v186_bound : Bounds v186 (13083013179 / 195312500000000000 : ℝ) (1674625702411 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v185_bound v168_bound (by norm_num) (by norm_num)

def v187 : ℝ := v13-v1

theorem v187_bound : Bounds v187 (315478672240096613 / 50000000000000000000 : ℝ) (78869668060024159 / 12500000000000000000 : ℝ) := by
  exact NumericBounds.sub v13_bound v1_bound (by norm_num) (by norm_num)

def v188 : ℝ := v13-v5

theorem v188_bound : Bounds v188 (37219744224220771651 / 100000000000000000000 : ℝ) (9304936056055192927 / 25000000000000000000 : ℝ) := by
  exact NumericBounds.sub v13_bound v5_bound (by norm_num) (by norm_num)

abbrev alice := v1

theorem alice_bounds : Bounds alice (2 / 1 : ℝ) (2 / 1 : ℝ) := v1_bound

abbrev bob := v5

theorem bob_bounds : Bounds bob (40852803280064855391 / 25000000000000000000 : ℝ) (6536448524810376863 / 4000000000000000000 : ℝ) := v5_bound

abbrev realCorrelation := v7

theorem realCorrelation_bounds : Bounds realCorrelation (112334976252295816239 / 100000000000000000000 : ℝ) (112334976252295816249 / 100000000000000000000 : ℝ) := v7_bound

abbrev imagCorrelation := v8

theorem imagCorrelation_bounds : Bounds imagCorrelation (0 / 1 : ℝ) (0 / 1 : ℝ) := v8_bound

abbrev determinant := v13

theorem determinant_bounds : Bounds determinant (100315478672240096613 / 50000000000000000000 : ℝ) (25078869668060024159 / 12500000000000000000 : ℝ) := v13_bound

abbrev discriminant := v20

theorem discriminant_bounds : Bounds discriminant (68754780995708344397 / 50000000000000000000 : ℝ) (137509561991416688851 / 100000000000000000000 : ℝ) := v20_bound

abbrev occupationFirst := v25

theorem occupationFirst_bounds : Bounds occupationFirst (37049174435578633609 / 100000000000000000000 : ℝ) (9262293608894658411 / 25000000000000000000 : ℝ) := v25_bound

abbrev occupationSecond := v30

theorem occupationSecond_bounds : Bounds occupationSecond (460387555838055179 / 100000000000000000000 : ℝ) (460387555838055213 / 100000000000000000000 : ℝ) := v30_bound

abbrev occupationConditional := v33

theorem occupationConditional_bounds : Bounds occupationConditional (22776738213692592821 / 100000000000000000000 : ℝ) (1138836910684629643 / 5000000000000000000 : ℝ) := v33_bound

abbrev weightA := v95

theorem weightA_bounds : Bounds weightA (387755901057622998341 / 100000000000000000000 : ℝ) (387755901057623004381 / 100000000000000000000 : ℝ) := v95_bound

abbrev weightB := v111

theorem weightB_bounds : Bounds weightB (69011303598830696611 / 6250000000000000000 : ℝ) (220836171516258232471 / 20000000000000000000 : ℝ) := v111_bound

abbrev weightR := v123

theorem weightR_bounds : Bounds weightR (-1243616422495620825601 / 100000000000000000000 : ℝ) (-1243616422495620806191 / 100000000000000000000 : ℝ) := v123_bound

abbrev weightI := v135

theorem weightI_bounds : Bounds weightI (0 / 1 : ℝ) (0 / 1 : ℝ) := v135_bound

abbrev holevo := v160

theorem holevo_bounds : Bounds holevo (34667116951908623351 / 100000000000000000000 : ℝ) (34667116951908624123 / 100000000000000000000 : ℝ) := v160_bound

abbrev intercept := v168

theorem intercept_bounds : Bounds intercept (-287045951674625702411 / 25000000000000000000 : ℝ) (-2242546497458013179 / 195312500000000000 : ℝ) := v168_bound

abbrev roundA := v172

theorem roundA_bounds : Bounds roundA (198942376995619 / 100000000000000000000 : ℝ) (198942377001659 / 100000000000000000000 : ℝ) := v172_bound

abbrev roundB := v173

theorem roundB_bounds : Bounds roundB (28483741767529 / 20000000000000000000 : ℝ) (8901169303389 / 6250000000000000000 : ℝ) := v173_bound

abbrev roundDeterminant := v184

theorem roundDeterminant_bounds : Bounds roundDeterminant (282066031 / 100000000000000000000 : ℝ) (282066033 / 100000000000000000000 : ℝ) := v184_bound

abbrev roundIntercept := v186

theorem roundIntercept_bounds : Bounds roundIntercept (13083013179 / 195312500000000000 : ℝ) (1674625702411 / 25000000000000000000 : ℝ) := v186_bound

abbrev strictA := v187

theorem strictA_bounds : Bounds strictA (315478672240096613 / 50000000000000000000 : ℝ) (78869668060024159 / 12500000000000000000 : ℝ) := v187_bound

abbrev strictB := v188

theorem strictB_bounds : Bounds strictB (37219744224220771651 / 100000000000000000000 : ℝ) (9304936056055192927 / 25000000000000000000 : ℝ) := v188_bound

theorem roundA_pos : 0 < roundA := lt_of_lt_of_le (by norm_num) roundA_bounds.1

theorem roundB_pos : 0 < roundB := lt_of_lt_of_le (by norm_num) roundB_bounds.1

theorem roundDeterminant_pos : 0 < roundDeterminant := lt_of_lt_of_le (by norm_num) roundDeterminant_bounds.1

theorem roundIntercept_pos : 0 < roundIntercept := lt_of_lt_of_le (by norm_num) roundIntercept_bounds.1

theorem strictA_pos : 0 < strictA := lt_of_lt_of_le (by norm_num) strictA_bounds.1

theorem strictB_pos : 0 < strictB := lt_of_lt_of_le (by norm_num) strictB_bounds.1

end CVQKD.HolevoScore.BenchmarkCertificate
