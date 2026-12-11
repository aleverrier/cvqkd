# v0.35 complete elaborated statements

Generated from the passed fresh-source closure audit. These are actual Lean
type reports, including all declaration binders and proof arguments. No
pretty-printer ellipsis is accepted. Definitions and their proof bodies remain
in the linked source tree; type printing alone is not certification.

Printed-type log SHA256: `c27ae5ff1fb7a5b2766b0471d9897969b22b2880a369ef17b212440c11b6c0c6`.

All 463 declaration types selected by the passed audit are included below,
with the six principal endpoints first. Generated/private declarations are retained
for exact coverage, including shared generated equations already named in the base.

[Scope and assumptions](SCOPE.md) ·
[Verification record](VERIFICATION.md) ·
[Source tree](../formal/CVQKD/V035)

## CVQKD.V035.integrated_finite_key_security

```lean
CVQKD.V035.integrated_finite_key_security.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) {E : Type u_2}
  [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K] [Fintype.{u_4} F]
  [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K] (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_2} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) (εPA : ℝ) (hε : LT.lt.{0} 0 εPA)
  (hlen :
    LE.le.{0} (↑ell)
      (HSub.hSub.{0, 0, 0}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar)) ↑m)
            ↑r)
          (CVQKD.Batched.deltaFin n cutoff η t))
        (HMul.hMul.{0, 0, 0} 2 (Real.logb 2 (HDiv.hDiv.{0, 0, 0} 1 εPA))))) :
  LE.le.{0}
      (HMul.hMul.{0, 0, 0} (1 / 2)
        (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
          (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
            (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash)
            (CVQKD.Batched.nativeIdealFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash))))
      (HAdd.hAdd.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) t u)
          (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
        (HDiv.hDiv.{0, 0, 0} εPA 2)) ∧
    LE.le.{0}
      (CVQKD.Batched.outputMismatchMass.{u_1, u_2, u_3, u_4}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
          (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash))
      (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))
```

## CVQKD.V035.integrated_finite_key_security_grid

```lean
CVQKD.V035.integrated_finite_key_security_grid.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) {E : Type u_2}
  [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K] [Fintype.{u_4} F]
  [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K] (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_2} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (grid : ℝ) (hgrid : LT.lt.{0} 0 grid)
  (hscore :
    Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
      ((CVQKD.HolevoScore.explicitGradient reference).gridRound grid).normalized)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.gridCeil grid (CVQKD.HolevoScore.explicitIntercept reference))
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} ((CVQKD.HolevoScore.explicitGradient reference).gridRound grid).mB
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) (εPA : ℝ) (hε : LT.lt.{0} 0 εPA)
  (hlen :
    LE.le.{0} (↑ell)
      (HSub.hSub.{0, 0, 0}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar)) ↑m)
            ↑r)
          (CVQKD.Batched.deltaFin n cutoff η t))
        (HMul.hMul.{0, 0, 0} 2 (Real.logb 2 (HDiv.hDiv.{0, 0, 0} 1 εPA))))) :
  LE.le.{0}
      (HMul.hMul.{0, 0, 0} (1 / 2)
        (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
          (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
            (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash)
            (CVQKD.Batched.nativeIdealFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash))))
      (HAdd.hAdd.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) t u)
          (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
        (HDiv.hDiv.{0, 0, 0} εPA 2)) ∧
    LE.le.{0}
      (CVQKD.Batched.outputMismatchMass.{u_1, u_2, u_3, u_4}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
          (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash))
      (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))
```

## CVQKD.V035.native_output_contract

```lean
CVQKD.V035.native_output_contract.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.V035.Protocol.{u_1} n m r q V) {E : Type u_2} [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E]
  [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] {F : Type u_3} {K : Type u_4} [Fintype.{u_3} F]
  [Fintype.{u_4} K] [DecidableEq.{u_4 + 1} K] [Nonempty.{u_4 + 1} K]
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_2} n E)
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_3} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  have actual :=
    CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_4, u_3}
      (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash;
  have ideal :=
    CVQKD.Batched.nativeIdealFlaggedState.{u_2, u_1, u_4, u_3}
      (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash;
  CVQKD.TraceClass.HermitianTC.Positive.{max (max (max u_1 u_2) u_3) u_4} actual ∧
    CVQKD.TraceClass.HermitianTC.Positive.{max (max (max u_1 u_2) u_3) u_4} ideal ∧
      Eq.{1} (CVQKD.TraceClass.HermitianTC.realTrace.{max (max (max u_1 u_2) u_3) u_4} actual) 1 ∧
        Eq.{1} (CVQKD.TraceClass.HermitianTC.realTrace.{max (max (max u_1 u_2) u_3) u_4} ideal) 1 ∧
          Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)}
              (CVQKD.Batched.completePublicMarginal.{u_1, u_3, u_4, u_2}
                (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) actual)
              (CVQKD.Batched.completePublicMarginal.{u_1, u_3, u_4, u_2}
                (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) ideal) ∧
            Eq.{max (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)) (u_4 + 1)} actual
                (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{max (max u_1 u_3) u_4, u_2}
                  (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity.{0, max (max u_1 u_3) u_4, u_2}
                    (CVQKD.Channels.nativeKernel.{max (max u_1 u_4) u_3} sourceParameter
                      (CVQKD.Batched.executionKernel.{u_1, u_3, u_4}
                        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) p hp hash))
                    (CVQKD.Channels.mixedModulationDensity.{u_2} n sourceParameter attack)
                    (CVQKD.VirtualSymmetry.recordMeasure n))) ∧
              ∀
                (a :
                  CVQKD.Batched.AbortTranscript.{u_1}
                    (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))),
                Eq.{u_2 + 1}
                  ((CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_3) u_4, u_2}
                      (Sum.inl.{u_1, max (max u_1 u_3) u_4} a))
                    actual)
                  ((CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_3) u_4, u_2}
                      (Sum.inl.{u_1, max (max u_1 u_3) u_4} a))
                    ideal)
```

## CVQKD.V035.normalized_fullRecordProperties

```lean
CVQKD.V035.normalized_fullRecordProperties.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.V035.Protocol.{u_2} n m r q V) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_1} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∃ W σ,
    CVQKD.V035Parallel.Optical.FullRecordProperties.{u_1, 0} n (CVQKD.Operator.normalizedMeasure n η)
      CVQKD.Components.bobVariance σ
      (Set.indicator.{0, u_1}
        (CVQKD.HolevoScore.KernelProtocol.test.{u_2}
            (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))).event
        (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack))
      W
      (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))
        (CVQKD.HolevoScore.Protocol.B.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) t u)
      (HPow.hPow.{0, 0, 0} 2
        (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑n) chiBar) (CVQKD.Batched.deltaFin n cutoff η t)))
```

## CVQKD.V035.normalized_joint_record_resource

```lean
CVQKD.V035.normalized_joint_record_resource.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.V035.Protocol.{u_2} n m r q V) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_1} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  CVQKD.V035.JointRecordResource.{u_1} n η
    (HPow.hPow.{0, 0, 0} 2
      (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑n) chiBar) (CVQKD.Batched.deltaFin n cutoff η t)))
    (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))
      (CVQKD.HolevoScore.Protocol.B.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) t u)
    (CVQKD.HolevoScore.KernelProtocol.test.{u_2}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))).event
    (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack)
```

## CVQKD.V035.normalized_good_prehash_witness

```lean
CVQKD.V035.normalized_good_prehash_witness.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_2} [Fintype.{u_2} V] [MeasurableSpace.{u_2} V] [MeasurableSingletonClass.{u_2} V]
  [TopologicalSpace.SeparableSpace.{u_1} E] (P : CVQKD.V035.Protocol.{u_2} n m r q V)
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_1} n E)
  (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∃ W,
    MeasureTheory.Integrable.{u_1, 0} W (CVQKD.VirtualSymmetry.recordMeasure n) ∧
      (∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
          CVQKD.TraceClass.HermitianTC.Positive.{u_1} (W z)) ∧
        LE.le.{0}
            (∫ (z : CVQKD.VirtualSymmetry.Records n),
              CVQKD.TraceClass.HermitianTC.realTrace.{u_1} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
            1 ∧
          LE.le.{0}
              (∫ (z : CVQKD.VirtualSymmetry.Records n),
                Norm.norm.{u_1}
                  (HSub.hSub.{u_1, u_1, u_1}
                    (Set.indicator.{0, u_1}
                      (CVQKD.HolevoScore.KernelProtocol.test.{u_2}
                          (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))).event
                      (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack) z)
                    (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
              (CVQKD.Batched.epsilonRed n cutoff η
                (CVQKD.HolevoScore.Protocol.A.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))
                (CVQKD.HolevoScore.Protocol.B.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) t u) ∧
            (∀
                (i :
                  Prod.{0, u_2} (CVQKD.Parallel.Reconciliation.RawTargets n)
                    (CVQKD.Batched.Batch.{u_2}
                      (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)))),
                CVQKD.TraceClass.HermitianTC.Positive.{u_1}
                  (CVQKD.V035.goodPrehashBlocks.{u_1, u_2}
                    (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) W i)) ∧
              LE.le.{0}
                  (∑ i,
                    CVQKD.TraceClass.HermitianTC.realTrace.{u_1}
                      (CVQKD.V035.goodPrehashBlocks.{u_1, u_2}
                        (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) W i))
                  1 ∧
                LE.le.{0}
                    (∑ i,
                      Norm.norm.{u_1}
                        (HSub.hSub.{u_1, u_1, u_1}
                          (CVQKD.V035.goodPrehashBlocks.{u_1, u_2}
                            (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))
                            (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack) i)
                          (CVQKD.V035.goodPrehashBlocks.{u_1, u_2}
                            (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) W i)))
                    (CVQKD.Batched.epsilonRed n cutoff η
                      (CVQKD.HolevoScore.Protocol.A.{u_2} (CVQKD.V035.Protocol.data.{u_2} P))
                      (CVQKD.HolevoScore.Protocol.B.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) t u) ∧
                  CVQKD.V035.WitnessedMinEntropyBound.{u_1, 0, u_2}
                    (CVQKD.V035.goodPrehashBlocks.{u_1, u_2}
                      (CVQKD.HolevoScore.Protocol.toKernel.{u_2} (CVQKD.V035.Protocol.data.{u_2} P)) W)
                    (HSub.hSub.{0, 0, 0}
                      (HSub.hSub.{0, 0, 0}
                        (HSub.hSub.{0, 0, 0}
                          (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar))
                          (CVQKD.Batched.deltaFin n cutoff η t))
                        ↑m)
                      ↑r)
```

## CVQKD.Batched.CompletePublicLabel

```lean
CVQKD.Batched.CompletePublicLabel.{u_1, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) (F : Type u_4) : Type (max u_4 u_1)
```

## CVQKD.Batched.acceptedKernel_weight_explicit

```lean
CVQKD.Batched.acceptedKernel_weight_explicit.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) (z : CVQKD.Parallel.Reconciliation.RawTargets n)
  (Q : CVQKD.Batched.Batch.{u_1} P) (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1}
    (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weight.{0, u_1} (CVQKD.Batched.acceptedKernel.{u_1} P)
      (Prod.mk.{0, u_1} z Q) xy)
    (ite.{1}
      (CVQKD.HolevoScore.KernelProtocol.accepted.{u_1} P z Q.2.2.1 xy ∧
        Eq.{u_1 + 1} (CVQKD.Batched.batch.{u_1} P z Q.2.2.1 xy) Q)
      (CVQKD.HolevoScore.KernelProtocol.jointSeedProbability.{u_1} P (Prod.mk.{0, u_1} z Q.2.2.1)) 0)
```

## CVQKD.Batched.actualFlaggedKeyState_eq_executionKernel

```lean
CVQKD.Batched.actualFlaggedKeyState_eq_executionKernel.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  {K : Type u_3} [Fintype.{u_2} F] [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] {E : Type u_4}
  [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  [TopologicalSpace.SeparableSpace.{u_4} E] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  {w : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_4} E}
  (hi : MeasureTheory.Integrable.{u_4, 0} w (CVQKD.VirtualSymmetry.recordMeasure n))
  (hw :
    ∀ᵐ (xy : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_4} (w xy)) :
  Eq.{max (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)) (u_4 + 1)}
    (CVQKD.Batched.actualFlaggedKeyState.{u_1, u_4, u_3, u_2} P p hash w)
    (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{max (max u_1 u_2) u_3, u_4}
      (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity.{0, max (max u_1 u_2) u_3, u_4}
        (CVQKD.Batched.executionKernel.{u_1, u_2, u_3} P p hp hash) w (CVQKD.VirtualSymmetry.recordMeasure n)))
```

## CVQKD.Batched.completePublicBlock

```lean
CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E)) :
  CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → CVQKD.TraceClass.HermitianTC.{u_4} E
```

## CVQKD.Batched.completePublicBlock._proof_1

```lean
CVQKD.Batched.completePublicBlock._proof_1.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_2} n m r q V) {F : Type u_3} {K : Type u_4} {E : Type u_1}
  [NormedAddCommGroup.{u_1} E] [CompleteSpace.{u_1} E] :
  CompleteSpace.{max u_1 (max u_2 u_3) u_4} (PiLp.{max (max u_2 u_3) u_4, u_1} 2 fun x => E)
```

## CVQKD.Batched.completePublicBlock.congr_simp

```lean
CVQKD.Batched.completePublicBlock.congr_simp.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  (ρ ρ✝ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E))
  (e_ρ : Eq.{(max u_4 (max u_3 u_2) u_1) + 1} ρ ρ✝) (a✝ a✝¹ : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F) :
  Eq.{(max u_2 u_1) + 1} a✝ a✝¹ →
    Eq.{u_4 + 1} (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ a✝)
      (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ✝ a✝¹)
```

## CVQKD.Batched.completePublicBlock.eq_1

```lean
CVQKD.Batched.completePublicBlock.eq_1.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E))
  (val : Unit) :
  Eq.{u_4 + 1} (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ (Sum.inl.{0, max u_1 u_2} val))
    ((CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_2) u_3, u_4}
        (Sum.inl.{u_1, max (max u_1 u_2) u_3} (Sum.inl.{0, u_1} ())))
      ρ)
```

## CVQKD.Batched.completePublicBlock.eq_2

```lean
CVQKD.Batched.completePublicBlock.eq_2.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E))
  (Q : CVQKD.Batched.Batch.{u_1} P) :
  Eq.{u_4 + 1}
    (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ
      (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
    ((CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_2) u_3, u_4}
        (Sum.inl.{u_1, max (max u_1 u_2) u_3} (Sum.inr.{0, u_1} Q)))
      ρ)
```

## CVQKD.Batched.completePublicBlock.eq_3

```lean
CVQKD.Batched.completePublicBlock.eq_3.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E))
  (Q : CVQKD.Batched.Batch.{u_1} P) (f : F) :
  Eq.{u_4 + 1}
    (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ
      (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f))))
    (∑ ab,
      (CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_2) u_3, u_4}
          (Sum.inr.{u_1, max (max u_1 u_2) u_3} (Prod.mk.{max u_2 u_3, u_1} (Prod.mk.{u_2, u_3} f ab) Q)))
        ρ)
```

## CVQKD.Batched.completePublicBlock.match_1

```lean
CVQKD.Batched.completePublicBlock.match_1.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  (motive : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → Sort u_3)
  (x✝ : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F) (h_1 : (val : Unit) → motive (Sum.inl.{0, max u_1 u_2} val))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
  (h_3 :
    (Q : CVQKD.Batched.Batch.{u_1} P) →
      (f : F) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)))) :
  motive x✝
```

## CVQKD.Batched.completePublicBlock_eq_pushforward

```lean
CVQKD.Batched.completePublicBlock_eq_pushforward.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E))
  (Q : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F) :
  Eq.{u_4 + 1} (CVQKD.Batched.completePublicBlock.{u_1, u_2, u_3, u_4} P ρ Q)
    (∑ i,
      ite.{u_4 + 1} (Eq.{max (u_1 + 1) (u_2 + 1)} (CVQKD.Batched.publicTranscript.{u_1, u_3, u_2} P i) Q)
        ((CVQKD.TraceClass.HermitianTC.diagonalBlock.{max (max u_1 u_2) u_3, u_4} i) ρ) 0)
```

## CVQKD.Batched.completePublicBlock_eq_pushforward._simp_1_10

```lean
CVQKD.Batched.completePublicBlock_eq_pushforward._simp_1_10.{u_1} {α : Type u_1} (x : α) :
  Eq.{1} (Eq.{u_1 + 1} (Option.some.{u_1} x) Option.none.{u_1}) False
```

## CVQKD.Batched.completePublicMarginal

```lean
CVQKD.Batched.completePublicMarginal.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [Fintype.{u_3} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E]
  (ρ :
    CVQKD.TraceClass.HermitianTC.{max u_4 (max u_3 u_2) u_1}
      (CVQKD.TraceClass.Blocks.{max (max u_3 u_2) u_1, u_4} (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) E)) :
  CVQKD.TraceClass.HermitianTC.{max u_4 u_2 u_1}
    (CVQKD.TraceClass.Blocks.{max u_2 u_1, u_4} (CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F) E)
```

## CVQKD.Batched.completePublicMarginal_ideal_eq_actual

```lean
CVQKD.Batched.completePublicMarginal_ideal_eq_actual.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  {K : Type u_3} [Fintype.{u_2} F] [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] {E : Type u_4}
  [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E] [Nonempty.{u_3 + 1} K]
  (p : F → ℝ) (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (w : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_4 + 1)}
    (CVQKD.Batched.completePublicMarginal.{u_1, u_2, u_3, u_4} P
      (CVQKD.Batched.idealFlaggedKeyState.{u_1, u_4, u_3, u_2} P p hash w))
    (CVQKD.Batched.completePublicMarginal.{u_1, u_2, u_3, u_4} P
      (CVQKD.Batched.actualFlaggedKeyState.{u_1, u_4, u_3, u_2} P p hash w))
```

## CVQKD.Batched.deltaFin.eq_1

```lean
CVQKD.Batched.deltaFin.eq_1 (n cutoff : ℕ) (η t : ℝ) :
  Eq.{1} (CVQKD.Batched.deltaFin n cutoff η t)
    (HAdd.hAdd.{0, 0, 0}
      (HDiv.hDiv.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 2 √2) √(HMul.hMul.{0, 0, 0} (↑n) t)) t)
        (Real.log 2))
      (Real.logb 2 (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)))
```

## CVQKD.Batched.execute_eq_accepted_iff

```lean
CVQKD.Batched.execute_eq_accepted_iff.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (z : CVQKD.Parallel.Reconciliation.RawTargets n) (v : V)
  (f : F) (xy : CVQKD.VirtualSymmetry.Records n) (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) :
  Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)} (CVQKD.Batched.execute.{u_1, u_2, u_3} P hash z v f xy)
      (Sum.inr.{u_1, max (max u_1 u_2) u_3} j) ↔
    CVQKD.HolevoScore.KernelProtocol.accepted.{u_1} P z v xy ∧
      Eq.{u_2 + 1} f j.1.1 ∧
        Eq.{u_1 + 1} (CVQKD.Batched.batch.{u_1} P z v xy) j.2 ∧
          ∃ d,
            Eq.{1} (CVQKD.HolevoScore.KernelProtocol.guess.{u_1} P z xy) (Option.some.{0} d) ∧
              Eq.{u_3 + 1} (Prod.mk.{u_3, u_3} (hash f d) (hash f z)) j.1.2
```

## CVQKD.Batched.executionKernel

```lean
CVQKD.Batched.executionKernel.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.{0, max (max u_3 u_2) u_1} (CVQKD.VirtualSymmetry.Records n)
    (CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K)
```

## CVQKD.Batched.executionKernel._proof_1

```lean
CVQKD.Batched.executionKernel._proof_1 : NeZero.{0} (HAdd.hAdd.{0, 0, 0} 1 1)
```

## CVQKD.Batched.executionKernel._proof_2

```lean
CVQKD.Batched.executionKernel._proof_2.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (i : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) :
  Measurable.{0, 0} (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i)
```

## CVQKD.Batched.executionKernel._proof_3

```lean
CVQKD.Batched.executionKernel._proof_3.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (i : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K)
  (xy : CVQKD.VirtualSymmetry.Records n) : LE.le.{0} 0 (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i xy)
```

## CVQKD.Batched.executionKernel._proof_4

```lean
CVQKD.Batched.executionKernel._proof_4.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (xy : CVQKD.VirtualSymmetry.Records n) :
  LE.le.{0} (∑ i, CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i xy) 1
```

## CVQKD.Batched.executionKernel.eq_1

```lean
CVQKD.Batched.executionKernel.eq_1.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  Eq.{(max (max u_3 u_2) u_1) + 1} (CVQKD.Batched.executionKernel.{u_1, u_2, u_3} P p hp hash)
    (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mk.{0, max (max u_1 u_2) u_3}
      (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash)
      (CVQKD.Batched.executionKernel._proof_2.{u_1, u_2, u_3} P p hp hash)
      (CVQKD.Batched.executionKernel._proof_3.{u_1, u_2, u_3} P p hp hash)
      (CVQKD.Batched.executionKernel._proof_4.{u_1, u_2, u_3} P p hp hash))
```

## CVQKD.Batched.executionWeight

```lean
CVQKD.Batched.executionWeight.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (i : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K) (xy : CVQKD.VirtualSymmetry.Records n) : ℝ
```

## CVQKD.Batched.executionWeight.congr_simp

```lean
CVQKD.Batched.executionWeight.congr_simp.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  [Fintype.{u_2} F] {inst✝ : DecidableEq.{u_3 + 1} K} [DecidableEq.{u_3 + 1} K] (p p✝ : F → ℝ) (e_p : Eq.{u_2 + 1} p p✝)
  (hash hash✝ : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (e_hash : Eq.{max (u_2 + 1) (u_3 + 1)} hash hash✝)
  (i i✝ : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K)
  (e_i : Eq.{max (u_1 + 1) ((max (max u_3 u_2) u_1) + 1)} i i✝) (xy xy✝ : CVQKD.VirtualSymmetry.Records n)
  (e_xy : Eq.{1} xy xy✝) :
  Eq.{1} (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i xy)
    (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p✝ hash✝ i✝ xy✝)
```

## CVQKD.Batched.executionWeight_abort

```lean
CVQKD.Batched.executionWeight_abort.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (a : CVQKD.Batched.AbortTranscript.{u_1} P)
  (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash (Sum.inl.{u_1, max (max u_1 u_2) u_3} a) xy)
    (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weight.{0, u_1} (CVQKD.Batched.abortKernel.{u_1} P) a xy)
```

## CVQKD.Batched.executionWeight_abort._simp_1_1

```lean
CVQKD.Batched.executionWeight_abort._simp_1_1.{u_1, u_4} {ι : Type u_1} {R : Type u_4}
  [NonUnitalNonAssocSemiring.{u_4} R] (s : Finset.{u_1} ι) (f : ι → R) (a : R) :
  Eq.{u_4 + 1} (∑ i ∈ s, HMul.hMul.{u_4, u_4, u_4} a (f i)) (HMul.hMul.{u_4, u_4, u_4} a (∑ i ∈ s, f i))
```

## CVQKD.Batched.executionWeight_accepted

```lean
CVQKD.Batched.executionWeight_accepted.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash (Sum.inr.{u_1, max (max u_1 u_2) u_3} j) xy)
    (CVQKD.Batched.acceptedKeyWeight.{u_1, u_2, u_3} P p hash j xy)
```

## CVQKD.Batched.executionWeight_accepted._simp_1_1

```lean
CVQKD.Batched.executionWeight_accepted._simp_1_1.{u_1, u_2, u_3} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3}
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (z : CVQKD.Parallel.Reconciliation.RawTargets n) (v : V)
  (f : F) (xy : CVQKD.VirtualSymmetry.Records n) (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) :
  Eq.{1}
    (Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)} (CVQKD.Batched.execute.{u_1, u_2, u_3} P hash z v f xy)
      (Sum.inr.{u_1, max (max u_1 u_2) u_3} j))
    (CVQKD.HolevoScore.KernelProtocol.accepted.{u_1} P z v xy ∧
      Eq.{u_2 + 1} f j.1.1 ∧
        Eq.{u_1 + 1} (CVQKD.Batched.batch.{u_1} P z v xy) j.2 ∧
          ∃ d,
            Eq.{1} (CVQKD.HolevoScore.KernelProtocol.guess.{u_1} P z xy) (Option.some.{0} d) ∧
              Eq.{u_3 + 1} (Prod.mk.{u_3, u_3} (hash f d) (hash f z)) j.1.2)
```

## CVQKD.Batched.executionWeight_eq_actualOutputWeight

```lean
CVQKD.Batched.executionWeight_eq_actualOutputWeight.{u_1, u_2, u_3} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  {K : Type u_3} [Fintype.{u_2} F] [DecidableEq.{u_3 + 1} K] (p : F → ℝ)
  (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (i : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K)
  (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i xy)
    (CVQKD.Batched.actualOutputWeight.{u_1, u_2, u_3} P p hash i xy)
```

## CVQKD.Batched.executionWeight_total

```lean
CVQKD.Batched.executionWeight_total.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_2} F]
  [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (∑ i, CVQKD.Batched.executionWeight.{u_1, u_2, u_3} P p hash i xy) 1
```

## CVQKD.Batched.executionWeight_total._simp_1_1

```lean
CVQKD.Batched.executionWeight_total._simp_1_1.{u_1, u_4} {ι : Type u_1} {R : Type u_4}
  [NonUnitalNonAssocSemiring.{u_4} R] (s : Finset.{u_1} ι) (f : ι → R) (a : R) :
  Eq.{u_4 + 1} (∑ i ∈ s, HMul.hMul.{u_4, u_4, u_4} a (f i)) (HMul.hMul.{u_4, u_4, u_4} a (∑ i ∈ s, f i))
```

## CVQKD.Batched.fullRecord_joint_key_abort

```lean
CVQKD.Batched.fullRecord_joint_key_abort.{u_1, u_2, u_3, u_4, u_5} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {E : Type u_2}
  [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K] [Fintype.{u_4} F]
  [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K] {L : Type u_5} [MeasurableSpace.{u_5} L]
  {μ : MeasureTheory.Measure.{u_5} L} [MeasureTheory.IsProbabilityMeasure.{u_5} μ] {s : L → ℝ}
  (hs : Measurable.{u_5, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_2} E}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_5, u_2} σ μ)
  (hσ0 : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_2} (σ l))
  (hσ1 : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l)) 1)
  (real witness : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_2} E)
  (hr : MeasureTheory.Integrable.{u_2, 0} real (CVQKD.VirtualSymmetry.recordMeasure n))
  (hw : MeasureTheory.Integrable.{u_2, 0} witness (CVQKD.VirtualSymmetry.recordMeasure n))
  (hrp :
    ∀ᵐ (xy : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_2} (real xy))
  (hwp :
    ∀ᵐ (xy : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_2} (witness xy))
  (hrm :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (real xy) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (hwm :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (witness xy) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (b d : ℝ)
  (herr :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{u_2}
          (HSub.hSub.{u_2, u_2, u_2}
            (Set.indicator.{0, u_2} (CVQKD.HolevoScore.KernelProtocol.test.{u_1} P).event real xy)
            (witness xy)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      d)
  (hdom :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{u_2}
        (CVQKD.TraceClass.HermitianTC.operator.{u_2}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_2} (fun x => witness (Prod.mk.{0, 0} x y))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, u_2, u_2} (HPow.hPow.{0, 0, 0} 2 b)
          (CVQKD.TraceClass.HermitianTC.operator.{u_2}
            (CVQKD.Parallel.Reconciliation.gaussianEveReference.{u_5, u_2} n s σ μ y))))
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) (epsPA : ℝ) (hε : LT.lt.{0} 0 epsPA)
  (hlen :
    LE.le.{0} (↑ell)
      (HSub.hSub.{0, 0, 0}
        (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) b) ↑m) ↑r)
        (HMul.hMul.{0, 0, 0} 2 (Real.logb 2 (HDiv.hDiv.{0, 0, 0} 1 epsPA))))) :
  LE.le.{0}
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
        (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
          (CVQKD.Batched.actualFlaggedKeyState.{u_1, u_2, u_3, u_4} P p hash real)
          (CVQKD.Batched.idealFlaggedKeyState.{u_1, u_2, u_3, u_4} P p hash real))))
    (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} d (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))) (HDiv.hDiv.{0, 0, 0} epsPA 2))
```

## CVQKD.Batched.fullRecord_joint_key_abort_bound

```lean
CVQKD.Batched.fullRecord_joint_key_abort_bound.{u_1, u_2, u_3, u_4, u_5} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {E : Type u_2}
  [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K] [Fintype.{u_4} F]
  [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K] {L : Type u_5} [MeasurableSpace.{u_5} L]
  {μ : MeasureTheory.Measure.{u_5} L} [MeasureTheory.IsProbabilityMeasure.{u_5} μ] {s : L → ℝ}
  (hs : Measurable.{u_5, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_2} E}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_5, u_2} σ μ)
  (hσ0 : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_2} (σ l))
  (hσ1 : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l)) 1)
  (real witness : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_2} E)
  (hr : MeasureTheory.Integrable.{u_2, 0} real (CVQKD.VirtualSymmetry.recordMeasure n))
  (hw : MeasureTheory.Integrable.{u_2, 0} witness (CVQKD.VirtualSymmetry.recordMeasure n))
  (hrp :
    ∀ᵐ (xy : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_2} (real xy))
  (hwp :
    ∀ᵐ (xy : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_2} (witness xy))
  (hrm :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (real xy) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (hwm :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (witness xy) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (A d : ℝ) (hA : LE.le.{0} 0 A)
  (herr :
    LE.le.{0}
      (∫ (xy : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{u_2}
          (HSub.hSub.{u_2, u_2, u_2}
            (Set.indicator.{0, u_2} (CVQKD.HolevoScore.KernelProtocol.test.{u_1} P).event real xy)
            (witness xy)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      d)
  (hdom :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{u_2}
        (CVQKD.TraceClass.HermitianTC.operator.{u_2}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_2} (fun x => witness (Prod.mk.{0, 0} x y))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, u_2, u_2} A
          (CVQKD.TraceClass.HermitianTC.operator.{u_2}
            (CVQKD.Parallel.Reconciliation.gaussianEveReference.{u_5, u_2} n s σ μ y))))
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) :
  LE.le.{0}
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
        (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
          (CVQKD.Batched.actualFlaggedKeyState.{u_1, u_2, u_3, u_4} P p hash real)
          (CVQKD.Batched.idealFlaggedKeyState.{u_1, u_2, u_3, u_4} P p hash real))))
    (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} d (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
      (HMul.hMul.{0, 0, 0} (1 / 2)
        √(HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} 2 ell)
            (CVQKD.HolevoScore.KernelProtocol.prehashCoefficient.{u_1} P A))))
```

## CVQKD.Batched.fullRecord_joint_key_abort_bound._simp_1_1

```lean
CVQKD.Batched.fullRecord_joint_key_abort_bound._simp_1_1.{u_1, u_2} {J : Type u_1} {E : Type u_2} [Fintype.{u_1} J]
  [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  (T S : J → CVQKD.TraceClass.HermitianTC.{u_2} E) :
  Eq.{(max u_2 u_1) + 1}
    (HSub.hSub.{max u_1 u_2, max u_1 u_2, max u_1 u_2} (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} T)
      (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} S))
    (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} fun j => HSub.hSub.{u_2, u_2, u_2} (T j) (S j))
```

## CVQKD.Batched.idealKeyBlocks_sum

```lean
CVQKD.Batched.idealKeyBlocks_sum.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2} {K : Type u_3} [Fintype.{u_3} K]
  [DecidableEq.{u_3 + 1} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] [Nonempty.{u_3 + 1} K] (p : F → ℝ) (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (w : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_4} E) (f : F)
  (Q : CVQKD.Batched.Batch.{u_1} P) :
  Eq.{u_4 + 1}
    (∑ ab,
      CVQKD.Batched.idealKeyBlocks.{u_1, u_4, u_3, u_2} P p hash w
        (Prod.mk.{max u_2 u_3, u_1} (Prod.mk.{u_2, u_3} f ab) Q))
    (∑ ab,
      CVQKD.Batched.actualKeyBlocks.{u_1, u_4, u_3, u_2} P p hash w
        (Prod.mk.{max u_2 u_3, u_1} (Prod.mk.{u_2, u_3} f ab) Q))
```

## CVQKD.Batched.idealKeyBlocks_sum._simp_1_1

```lean
CVQKD.Batched.idealKeyBlocks_sum._simp_1_1.{u_1} {α : Type u_1} [Fintype.{u_1} α] (x : α) :
  Eq.{1} (Membership.mem.{u_1, u_1} Finset.univ.{u_1} x) True
```

## CVQKD.Batched.nativeActualFlaggedState_eq_executionKernel

```lean
CVQKD.Batched.nativeActualFlaggedState_eq_executionKernel.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  {K : Type u_3} [Fintype.{u_2} F] [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] {E : Type u_4}
  [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  [TopologicalSpace.SeparableSpace.{u_4} E] (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_4} n E) (p : F → ℝ)
  (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_2} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  Eq.{max (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)) (u_4 + 1)}
    (CVQKD.Batched.nativeActualFlaggedState.{u_4, u_1, u_3, u_2} P sourceParameter attack p hash)
    (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{max (max u_1 u_2) u_3, u_4}
      (CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity.{0, max (max u_1 u_2) u_3, u_4}
        (CVQKD.Channels.nativeKernel.{max (max u_1 u_3) u_2} sourceParameter
          (CVQKD.Batched.executionKernel.{u_1, u_2, u_3} P p hp hash))
        (CVQKD.Channels.mixedModulationDensity.{u_4} n sourceParameter attack) (CVQKD.VirtualSymmetry.recordMeasure n)))
```

## CVQKD.Batched.native_completePublicMarginal_ideal_eq_actual

```lean
CVQKD.Batched.native_completePublicMarginal_ideal_eq_actual.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V]
  [MeasurableSingletonClass.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  {K : Type u_3} [Fintype.{u_2} F] [Fintype.{u_3} K] [DecidableEq.{u_3 + 1} K] {E : Type u_4}
  [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E] [Nonempty.{u_3 + 1} K]
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_4} n E)
  (p : F → ℝ) (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_4 + 1)}
    (CVQKD.Batched.completePublicMarginal.{u_1, u_2, u_3, u_4} P
      (CVQKD.Batched.nativeIdealFlaggedState.{u_4, u_1, u_3, u_2} P sourceParameter attack p hash))
    (CVQKD.Batched.completePublicMarginal.{u_1, u_2, u_3, u_4} P
      (CVQKD.Batched.nativeActualFlaggedState.{u_4, u_1, u_3, u_2} P sourceParameter attack p hash))
```

## CVQKD.Batched.output.eq_1

```lean
CVQKD.Batched.output.eq_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) (v : V) (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{u_1 + 1} (CVQKD.Batched.output.{u_1} P z v xy) (Prod.mk.{0, u_1} z (CVQKD.Batched.batch.{u_1} P z v xy))
```

## CVQKD.Batched.publicTranscript.eq_1

```lean
CVQKD.Batched.publicTranscript.eq_1.{u_1, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_4}
  (val : Unit) :
  Eq.{(max u_4 u_1) + 1}
    (CVQKD.Batched.publicTranscript.{u_1, u_3, u_4} P (Sum.inl.{u_1, max (max u_1 u_3) u_4} (Sum.inl.{0, u_1} val)))
    (Sum.inl.{0, max u_1 u_4} ())
```

## CVQKD.Batched.publicTranscript.eq_2

```lean
CVQKD.Batched.publicTranscript.eq_2.{u_1, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_4}
  (Q : CVQKD.Batched.Batch.{u_1} P) :
  Eq.{(max u_4 u_1) + 1}
    (CVQKD.Batched.publicTranscript.{u_1, u_3, u_4} P (Sum.inl.{u_1, max (max u_1 u_3) u_4} (Sum.inr.{0, u_1} Q)))
    (Sum.inr.{0, max u_1 u_4} (Prod.mk.{u_1, u_4} Q Option.none.{u_4}))
```

## CVQKD.Batched.publicTranscript.eq_3

```lean
CVQKD.Batched.publicTranscript.eq_3.{u_1, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_4}
  (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_4, u_3} P F K) :
  Eq.{(max u_4 u_1) + 1} (CVQKD.Batched.publicTranscript.{u_1, u_3, u_4} P (Sum.inr.{u_1, max (max u_1 u_3) u_4} j))
    (Sum.inr.{0, max u_1 u_4} (Prod.mk.{u_1, u_4} j.2 (Option.some.{u_4} j.1.1)))
```

## CVQKD.Gaussian.aN.eq_1

```lean
CVQKD.Gaussian.aN.eq_1 (n : ℕ) :
  Eq.{1} (CVQKD.Gaussian.aN n)
    (HMul.hMul.{0, 0, 0}
      (HMul.hMul.{0, 0, 0} (HSub.hSub.{0, 0, 0} (↑n) 1) (HPow.hPow.{0, 0, 0} (HSub.hSub.{0, 0, 0} (↑n) 2) 2))
      (HSub.hSub.{0, 0, 0} (↑n) 3))
```

## CVQKD.HolevoScore.Protocol.accepted.eq_1

```lean
CVQKD.HolevoScore.Protocol.accepted.eq_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {F : Type u_1} [Fintype.{u_1} F] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q F)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) (f : F)
  (p : Prod.{0, 0} (CVQKD.VirtualSymmetry.Outcome n) (CVQKD.VirtualSymmetry.Outcome n)) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.accepted.{u_1} P z f p)
    (CVQKD.HolevoScore.Protocol.bobAccept.{u_1} P p.2 ∧
      ∃ zhat,
        Eq.{1} (CVQKD.HolevoScore.Protocol.guess.{u_1} P z p) (Option.some.{0} zhat) ∧
          Eq.{1} (CVQKD.HolevoScore.Protocol.verification.{u_1} P f zhat)
              (CVQKD.HolevoScore.Protocol.verification.{u_1} P f z) ∧
            CVQKD.HolevoScore.Protocol.certifiedAccept.{u_1} P p.1
              (CVQKD.Parallel.Reconciliation.announce n (CVQKD.HolevoScore.Protocol.divisible.{u_1} P) q z p.2) zhat)
```

## CVQKD.HolevoScore.Protocol.mk.congr_simp

```lean
CVQKD.HolevoScore.Protocol.mk.congr_simp.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {F : Type u_1} [Fintype.{u_1} F] (divisible : Dvd.dvd.{0} 4 n) (n_pos : LT.lt.{0} 0 n)
  (verification_pos : LT.lt.{0} 0 r) (score score✝ : CVQKD.HolevoScore.Score) (e_score : Eq.{1} score score✝)
  (score_psd : score.psd) (score_nonzero : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} score.mA score.mB)) (A A✝ : ℝ)
  (e_A : Eq.{1} A A✝) (B B✝ : ℝ) (e_B : Eq.{1} B B✝) (tau tau✝ : ℝ) (e_tau : Eq.{1} tau tau✝)
  (alice_upper_pos : LT.lt.{0} 0 A) (bob_upper_pos : LT.lt.{0} 0 B) (tau_pos : LT.lt.{0} 0 tau)
  (radiusMax_bound : LE.le.{0} (√(HMul.hMul.{0, 0, 0} (↑n) B)) q.radiusMax)
  (H H✝ : Matrix.{0, 0, 0} (Fin m) (Fin (HMul.hMul.{0, 0, 0} 2 n)) (ZMod 2)) (e_H : Eq.{1} H H✝)
  (decoder decoder✝ :
    CVQKD.VirtualSymmetry.Outcome n →
      CVQKD.Parallel.Reconciliation.Announcement n q →
        CVQKD.Parallel.Reconciliation.Syndrome m → Option.{0} (CVQKD.Parallel.Reconciliation.RawTargets n))
  (e_decoder : Eq.{1} decoder decoder✝)
  (decoder_measurable :
    ∀ (c : CVQKD.Parallel.Reconciliation.Announcement n q) (s : CVQKD.Parallel.Reconciliation.Syndrome m),
      Measurable.{0, 0} fun X => decoder X c s)
  (verification verification✝ :
    F → CVQKD.Parallel.Reconciliation.RawTargets n → CVQKD.Parallel.Reconciliation.VerificationTag r)
  (e_verification : Eq.{u_1 + 1} verification verification✝) (seedProbability seedProbability✝ : F → ℝ)
  (e_seedProbability : Eq.{u_1 + 1} seedProbability seedProbability✝)
  (seed_nonneg : ∀ (f : F), LE.le.{0} 0 (seedProbability f)) (seed_sum : Eq.{1} (∑ f, seedProbability f) 1)
  (twoUniversal :
    ∀ (z z' : CVQKD.Parallel.Reconciliation.RawTargets n),
      Ne.{1} z z' →
        LE.le.{0} (∑ f, ite.{1} (Eq.{1} (verification f z) (verification f z')) (seedProbability f) 0)
          (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))) :
  Eq.{u_1 + 1}
    (CVQKD.HolevoScore.Protocol.mk.{u_1} divisible n_pos verification_pos score score_psd score_nonzero A B tau
      alice_upper_pos bob_upper_pos tau_pos radiusMax_bound H decoder decoder_measurable verification seedProbability
      seed_nonneg seed_sum twoUniversal)
    (CVQKD.HolevoScore.Protocol.mk.{u_1} divisible n_pos verification_pos score✝ (Eq.ndrec.{0, 1} score_psd e_score)
      (Eq.ndrec.{0, 1} score_nonzero e_score) A✝ B✝ tau✝ (Eq.ndrec.{0, 1} alice_upper_pos e_A)
      (Eq.ndrec.{0, 1} bob_upper_pos e_B) (Eq.ndrec.{0, 1} tau_pos e_tau) (Eq.ndrec.{0, 1} radiusMax_bound e_B) H✝
      decoder✝
      (Eq.ndrec.{0, 1} (motive := fun decoder =>
        ∀ (c : CVQKD.Parallel.Reconciliation.Announcement n q) (s : CVQKD.Parallel.Reconciliation.Syndrome m),
          Measurable.{0, 0} fun X => decoder X c s)
        decoder_measurable e_decoder)
      verification✝ seedProbability✝
      (Eq.ndrec.{0, u_1 + 1} (motive := fun seedProbability => ∀ (f : F), LE.le.{0} 0 (seedProbability f)) seed_nonneg
        e_seedProbability)
      (Eq.ndrec.{0, u_1 + 1} seed_sum e_seedProbability)
      (Eq.ndrec.{0, u_1 + 1} (motive := fun verification =>
        ∀ (z z' : CVQKD.Parallel.Reconciliation.RawTargets n),
          Ne.{1} z z' →
            LE.le.{0} (∑ f, ite.{1} (Eq.{1} (verification f z) (verification f z')) (seedProbability✝ f) 0)
              (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
        (Eq.ndrec.{0, u_1 + 1} (motive := fun seedProbability =>
          ∀ (z z' : CVQKD.Parallel.Reconciliation.RawTargets n),
            Ne.{1} z z' →
              LE.le.{0} (∑ f, ite.{1} (Eq.{1} (verification f z) (verification f z')) (seedProbability f) 0)
                (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
          twoUniversal e_seedProbability)
        e_verification))
```

## CVQKD.HolevoScore.Protocol.rescale

```lean
CVQKD.HolevoScore.Protocol.rescale.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  CVQKD.HolevoScore.Protocol.{u_1} n m r q V
```

## CVQKD.HolevoScore.Protocol.rescale._proof_1

```lean
CVQKD.HolevoScore.Protocol.rescale._proof_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  ((CVQKD.HolevoScore.Protocol.score.{u_1} P).rescale k).psd
```

## CVQKD.HolevoScore.Protocol.rescale._proof_2

```lean
CVQKD.HolevoScore.Protocol.rescale._proof_2.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  LT.lt.{0} 0
    (HAdd.hAdd.{0, 0, 0} ((CVQKD.HolevoScore.Protocol.score.{u_1} P).rescale k).mA
      ((CVQKD.HolevoScore.Protocol.score.{u_1} P).rescale k).mB)
```

## CVQKD.HolevoScore.Protocol.rescale._proof_3

```lean
CVQKD.HolevoScore.Protocol.rescale._proof_3.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  LT.lt.{0} 0 (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.Protocol.tau.{u_1} P) k)
```

## CVQKD.HolevoScore.Protocol.rescale.congr_simp

```lean
CVQKD.HolevoScore.Protocol.rescale.congr_simp.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P P✝ : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (e_P : Eq.{u_1 + 1} P P✝)
  (k k✝ : ℝ) (e_k : Eq.{1} k k✝) (hk : LT.lt.{0} 0 k) :
  Eq.{u_1 + 1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk)
    (CVQKD.HolevoScore.Protocol.rescale.{u_1} P✝ k✝ (Eq.ndrec.{0, 1} hk e_k))
```

## CVQKD.HolevoScore.Protocol.rescale.eq_1

```lean
CVQKD.HolevoScore.Protocol.rescale.eq_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  Eq.{u_1 + 1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk)
    (CVQKD.HolevoScore.Protocol.mk.{u_1} (CVQKD.HolevoScore.Protocol.divisible.{u_1} P)
      (CVQKD.HolevoScore.Protocol.n_pos.{u_1} P) (CVQKD.HolevoScore.Protocol.verification_pos.{u_1} P)
      ((CVQKD.HolevoScore.Protocol.score.{u_1} P).rescale k) (CVQKD.HolevoScore.Protocol.rescale._proof_1.{u_1} P k hk)
      (CVQKD.HolevoScore.Protocol.rescale._proof_2.{u_1} P k hk) (CVQKD.HolevoScore.Protocol.A.{u_1} P)
      (CVQKD.HolevoScore.Protocol.B.{u_1} P) (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.Protocol.tau.{u_1} P) k)
      (CVQKD.HolevoScore.Protocol.alice_upper_pos.{u_1} P) (CVQKD.HolevoScore.Protocol.bob_upper_pos.{u_1} P)
      (CVQKD.HolevoScore.Protocol.rescale._proof_3.{u_1} P k hk) (CVQKD.HolevoScore.Protocol.radiusMax_bound.{u_1} P)
      (CVQKD.HolevoScore.Protocol.H.{u_1} P) (CVQKD.HolevoScore.Protocol.decoder.{u_1} P)
      (CVQKD.HolevoScore.Protocol.decoder_measurable.{u_1} P) (CVQKD.HolevoScore.Protocol.verification.{u_1} P)
      (CVQKD.HolevoScore.Protocol.seedProbability.{u_1} P) (CVQKD.HolevoScore.Protocol.seed_nonneg.{u_1} P)
      (CVQKD.HolevoScore.Protocol.seed_sum.{u_1} P) (CVQKD.HolevoScore.Protocol.twoUniversal.{u_1} P))
```

## CVQKD.HolevoScore.Protocol.rescale_accepted

```lean
CVQKD.HolevoScore.Protocol.rescale_accepted.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) (v : V) (xy : CVQKD.VirtualSymmetry.Records n) :
  CVQKD.HolevoScore.Protocol.accepted.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk) z v xy ↔
    CVQKD.HolevoScore.Protocol.accepted.{u_1} P z v xy
```

## CVQKD.HolevoScore.Protocol.rescale_accepted._simp_1_2

```lean
CVQKD.HolevoScore.Protocol.rescale_accepted._simp_1_2.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k)
  (X : CVQKD.VirtualSymmetry.Outcome n) (c : CVQKD.Parallel.Reconciliation.Announcement n q)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.certifiedAccept.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk) X c z)
    (CVQKD.HolevoScore.Protocol.certifiedAccept.{u_1} P X c z)
```

## CVQKD.HolevoScore.Protocol.rescale_certifiedAccept

```lean
CVQKD.HolevoScore.Protocol.rescale_certifiedAccept.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k)
  (X : CVQKD.VirtualSymmetry.Outcome n) (c : CVQKD.Parallel.Reconciliation.Announcement n q)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) :
  CVQKD.HolevoScore.Protocol.certifiedAccept.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk) X c z ↔
    CVQKD.HolevoScore.Protocol.certifiedAccept.{u_1} P X c z
```

## CVQKD.HolevoScore.Protocol.rescale_statisticalTest

```lean
CVQKD.HolevoScore.Protocol.rescale_statisticalTest.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.statisticalTest.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk))
    (CVQKD.HolevoScore.Protocol.statisticalTest.{u_1} P)
```

## CVQKD.HolevoScore.Protocol.rescale_toKernel

```lean
CVQKD.HolevoScore.Protocol.rescale_toKernel.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k) :
  Eq.{u_1 + 1} (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk))
    (CVQKD.HolevoScore.Protocol.toKernel.{u_1} P)
```

## CVQKD.HolevoScore.Protocol.rescale_upperScore

```lean
CVQKD.HolevoScore.Protocol.rescale_upperScore.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) (k : ℝ) (hk : LT.lt.{0} 0 k)
  (X : CVQKD.VirtualSymmetry.Outcome n) (c : CVQKD.Parallel.Reconciliation.Announcement n q)
  (z : CVQKD.Parallel.Reconciliation.RawTargets n) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.upperScore.{u_1} (CVQKD.HolevoScore.Protocol.rescale.{u_1} P k hk) X c z)
    (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.Protocol.upperScore.{u_1} P X c z) k)
```

## CVQKD.HolevoScore.Score.actual_mean

```lean
CVQKD.HolevoScore.Score.actual_mean (M : CVQKD.HolevoScore.Score) (hM : M.psd)
  (hne : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.mA M.mB)) (n : ℕ) (hn : LT.lt.{0} 0 n) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) :
  MeasureTheory.Integrable.{0, 0} (fun z => M.value (CVQKD.Parallel.Probability.empiricalGram n z))
      (CVQKD.Parallel.Probability.actualRecordLaw n Λ) ∧
    Eq.{1}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        M.value (CVQKD.Parallel.Probability.empiricalGram n z) ∂CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      (M.value (CVQKD.Parallel.Probability.componentParameters Λ))
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_1

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2] [NeZero.{u_2} 2] :
  Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_2

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3] [NeZero.{u_2} 3] :
  Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_3

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4] [NeZero.{u_2} 4] :
  Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_4

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_5

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_6

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀} (n : ℤ) :
  Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.HolevoScore.Score.actual_mean._simp_1_7

```lean
CVQKD.HolevoScore.Score.actual_mean._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R]
  (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.HolevoScore.Score.difference.eq_1

```lean
CVQKD.HolevoScore.Score.difference.eq_1 (M N : CVQKD.HolevoScore.Score) :
  Eq.{1} (M.difference N)
    { mA := HSub.hSub.{0, 0, 0} M.mA N.mA, mB := HSub.hSub.{0, 0, 0} M.mB N.mB, qR := HSub.hSub.{0, 0, 0} M.qR N.qR,
      qI := HSub.hSub.{0, 0, 0} M.qI N.qI }
```

## CVQKD.HolevoScore.Score.gridRound

```lean
CVQKD.HolevoScore.Score.gridRound (M : CVQKD.HolevoScore.Score) (h : ℝ) : CVQKD.HolevoScore.Score
```

## CVQKD.HolevoScore.Score.gridRound_correlation_error

```lean
CVQKD.HolevoScore.Score.gridRound_correlation_error (M : CVQKD.HolevoScore.Score) {h : ℝ} (hh : LT.lt.{0} 0 h) :
  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (M.gridRound h).qR M.qR)) (HDiv.hDiv.{0, 0, 0} h 2) ∧
    LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (M.gridRound h).qI M.qI)) (HDiv.hDiv.{0, 0, 0} h 2)
```

## CVQKD.HolevoScore.Score.gridRound_diagonal_margin

```lean
CVQKD.HolevoScore.Score.gridRound_diagonal_margin (M : CVQKD.HolevoScore.Score) {h : ℝ} (hh : LT.lt.{0} 0 h) :
  LE.le.{0} h (HSub.hSub.{0, 0, 0} (M.gridRound h).mA M.mA) ∧ LE.le.{0} h (HSub.hSub.{0, 0, 0} (M.gridRound h).mB M.mB)
```

## CVQKD.HolevoScore.Score.gridRound_difference_posDef

```lean
CVQKD.HolevoScore.Score.gridRound_difference_posDef (M : CVQKD.HolevoScore.Score) {h : ℝ} (hh : LT.lt.{0} 0 h) :
  Matrix.PosDef.{0, 0} ((M.gridRound h).difference M).matrix
```

## CVQKD.HolevoScore.Score.gridRound_difference_psd

```lean
CVQKD.HolevoScore.Score.gridRound_difference_psd (M : CVQKD.HolevoScore.Score) {h : ℝ} (hh : LT.lt.{0} 0 h) :
  ((M.gridRound h).difference M).psd
```

## CVQKD.HolevoScore.Score.gridRound_psd

```lean
CVQKD.HolevoScore.Score.gridRound_psd (M : CVQKD.HolevoScore.Score) (hM : M.psd) {h : ℝ} (hh : LT.lt.{0} 0 h) :
  (M.gridRound h).psd
```

## CVQKD.HolevoScore.Score.normalized

```lean
CVQKD.HolevoScore.Score.normalized (M : CVQKD.HolevoScore.Score) : CVQKD.HolevoScore.Score
```

## CVQKD.HolevoScore.Score.normalized.eq_1

```lean
CVQKD.HolevoScore.Score.normalized.eq_1 (M : CVQKD.HolevoScore.Score) : Eq.{1} M.normalized (M.rescale M.mB)
```

## CVQKD.HolevoScore.Score.normalized_bob

```lean
CVQKD.HolevoScore.Score.normalized_bob (M : CVQKD.HolevoScore.Score) (hB : LT.lt.{0} 0 M.mB) : Eq.{1} M.normalized.mB 1
```

## CVQKD.HolevoScore.Score.normalized_eq_residual

```lean
CVQKD.HolevoScore.Score.normalized_eq_residual (M : CVQKD.HolevoScore.Score) (hB : LT.lt.{0} 0 M.mB) :
  Eq.{1} M.normalized (CVQKD.HolevoScore.residualScore M.prediction M.penalty)
```

## CVQKD.HolevoScore.Score.normalized_mean

```lean
CVQKD.HolevoScore.Score.normalized_mean (M : CVQKD.HolevoScore.Score) (hB : LT.lt.{0} 0 M.mB) (g : Fin 4 → ℝ) :
  Eq.{1} (CVQKD.HolevoScore.residualMean M.prediction M.penalty g) (HDiv.hDiv.{0, 0, 0} (M.value g) M.mB)
```

## CVQKD.HolevoScore.Score.normalized_nonzero

```lean
CVQKD.HolevoScore.Score.normalized_nonzero (M : CVQKD.HolevoScore.Score) (hM : M.psd) (hB : LT.lt.{0} 0 M.mB) :
  LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.normalized.mA M.normalized.mB)
```

## CVQKD.HolevoScore.Score.normalized_psd

```lean
CVQKD.HolevoScore.Score.normalized_psd (M : CVQKD.HolevoScore.Score) (hM : M.psd) (hB : LT.lt.{0} 0 M.mB) :
  M.normalized.psd
```

## CVQKD.HolevoScore.Score.normalized_statistic

```lean
CVQKD.HolevoScore.Score.normalized_statistic (M : CVQKD.HolevoScore.Score) (hB : LT.lt.{0} 0 M.mB) (n : ℕ)
  (X Y : CVQKD.VirtualSymmetry.Outcome n) :
  Eq.{1} (CVQKD.HolevoScore.residualStatistic n M.prediction M.penalty X Y)
    (HDiv.hDiv.{0, 0, 0} (M.value (CVQKD.Parallel.Reconciliation.empiricalGram n X Y)) M.mB)
```

## CVQKD.HolevoScore.Score.normalized_value

```lean
CVQKD.HolevoScore.Score.normalized_value (M : CVQKD.HolevoScore.Score) (g : Fin 4 → ℝ) :
  Eq.{1} (M.normalized.value g) (HDiv.hDiv.{0, 0, 0} (M.value g) M.mB)
```

## CVQKD.HolevoScore.Score.penalty

```lean
CVQKD.HolevoScore.Score.penalty (M : CVQKD.HolevoScore.Score) : ℝ
```

## CVQKD.HolevoScore.Score.penalty.eq_1

```lean
CVQKD.HolevoScore.Score.penalty.eq_1 (M : CVQKD.HolevoScore.Score) :
  Eq.{1} M.penalty
    (HSub.hSub.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} M.mA M.mB) (HPow.hPow.{0, 0, 0} (Norm.norm.{0} M.prediction) 2))
```

## CVQKD.HolevoScore.Score.penalty_formula

```lean
CVQKD.HolevoScore.Score.penalty_formula (M : CVQKD.HolevoScore.Score) :
  Eq.{1} M.penalty
    (HSub.hSub.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} M.mA M.mB)
      (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} M.qR 2) (HPow.hPow.{0, 0, 0} M.qI 2))
        (HMul.hMul.{0, 0, 0} 4 (HPow.hPow.{0, 0, 0} M.mB 2))))
```

## CVQKD.HolevoScore.Score.penalty_nonneg

```lean
CVQKD.HolevoScore.Score.penalty_nonneg (M : CVQKD.HolevoScore.Score) (hM : M.psd) (hB : LT.lt.{0} 0 M.mB) :
  LE.le.{0} 0 M.penalty
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_1

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2]
  [NeZero.{u_2} 2] : Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_2

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3]
  [NeZero.{u_2} 3] : Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_3

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4]
  [NeZero.{u_2} 4] : Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_4

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_5

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_6

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀} (n : ℤ) :
  Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_7

```lean
CVQKD.HolevoScore.Score.penalty_nonneg._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R]
  (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.HolevoScore.Score.prediction

```lean
CVQKD.HolevoScore.Score.prediction (M : CVQKD.HolevoScore.Score) : ℂ
```

## CVQKD.HolevoScore.Score.prediction._proof_1

```lean
CVQKD.HolevoScore.Score.prediction._proof_1 : (HAdd.hAdd.{0, 0, 0} 1 1).AtLeastTwo
```

## CVQKD.HolevoScore.Score.prediction.eq_1

```lean
CVQKD.HolevoScore.Score.prediction.eq_1 (M : CVQKD.HolevoScore.Score) :
  Eq.{1} M.prediction
    { re := HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} M.qR) (HMul.hMul.{0, 0, 0} 2 M.mB),
      im := HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} M.qI) (HMul.hMul.{0, 0, 0} 2 M.mB) }
```

## CVQKD.HolevoScore.Score.prediction_norm_sq

```lean
CVQKD.HolevoScore.Score.prediction_norm_sq (M : CVQKD.HolevoScore.Score) :
  Eq.{1} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} M.prediction) 2)
    (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} M.qR 2) (HPow.hPow.{0, 0, 0} M.qI 2))
      (HMul.hMul.{0, 0, 0} 4 (HPow.hPow.{0, 0, 0} M.mB 2)))
```

## CVQKD.HolevoScore.Score.region.eq_1

```lean
CVQKD.HolevoScore.Score.region.eq_1 (M : CVQKD.HolevoScore.Score) (n : ℕ) (u tau : ℝ) :
  Eq.{1} (M.region n u tau)
    (Set.ofPred.{0} fun g =>
      Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g ∧
        LE.le.{0} (M.value g) (HDiv.hDiv.{0, 0, 0} tau (CVQKD.Parallel.Probability.kappaMinus n u)))
```

## CVQKD.HolevoScore.Score.rescale

```lean
CVQKD.HolevoScore.Score.rescale (M : CVQKD.HolevoScore.Score) (k : ℝ) : CVQKD.HolevoScore.Score
```

## CVQKD.HolevoScore.Score.rescale.eq_1

```lean
CVQKD.HolevoScore.Score.rescale.eq_1 (M : CVQKD.HolevoScore.Score) (k : ℝ) :
  Eq.{1} (M.rescale k)
    { mA := HDiv.hDiv.{0, 0, 0} M.mA k, mB := HDiv.hDiv.{0, 0, 0} M.mB k, qR := HDiv.hDiv.{0, 0, 0} M.qR k,
      qI := HDiv.hDiv.{0, 0, 0} M.qI k }
```

## CVQKD.HolevoScore.Score.rescale_acceptance

```lean
CVQKD.HolevoScore.Score.rescale_acceptance (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ)
  (A B tau : ℝ) : Eq.{1} ((M.rescale k).acceptance n A B (HDiv.hDiv.{0, 0, 0} tau k)) (M.acceptance n A B tau)
```

## CVQKD.HolevoScore.Score.rescale_lower_event

```lean
CVQKD.HolevoScore.Score.rescale_lower_event (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ)
  (g : Fin 4 → ℝ) (κ : ℝ) :
  Eq.{1}
    (Set.ofPred.{0} fun z =>
      LT.lt.{0} ((M.rescale k).value (CVQKD.Parallel.Probability.empiricalGram n z))
        (HMul.hMul.{0, 0, 0} ((M.rescale k).value g) κ))
    (Set.ofPred.{0} fun z =>
      LT.lt.{0} (M.value (CVQKD.Parallel.Probability.empiricalGram n z)) (HMul.hMul.{0, 0, 0} (M.value g) κ))
```

## CVQKD.HolevoScore.Score.rescale_psd

```lean
CVQKD.HolevoScore.Score.rescale_psd (M : CVQKD.HolevoScore.Score) (hM : M.psd) {k : ℝ} (hk : LT.lt.{0} 0 k) :
  (M.rescale k).psd
```

## CVQKD.HolevoScore.Score.rescale_reconstructionAllowance

```lean
CVQKD.HolevoScore.Score.rescale_reconstructionAllowance (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k)
  (q : CVQKD.Parallel.Reconciliation.Quantization) (A B : ℝ) :
  Eq.{1} ((M.rescale k).reconstructionAllowance q A B) (HDiv.hDiv.{0, 0, 0} (M.reconstructionAllowance q A B) k)
```

## CVQKD.HolevoScore.Score.rescale_region

```lean
CVQKD.HolevoScore.Score.rescale_region (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ) (u tau : ℝ) :
  Eq.{1} ((M.rescale k).region n u (HDiv.hDiv.{0, 0, 0} tau k)) (M.region n u tau)
```

## CVQKD.HolevoScore.Score.rescale_scale

```lean
CVQKD.HolevoScore.Score.rescale_scale (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : Ne.{1} k 0) :
  Eq.{1} ((M.rescale k).scale k) M
```

## CVQKD.HolevoScore.Score.rescale_scale._simp_1_3

```lean
CVQKD.HolevoScore.Score.rescale_scale._simp_1_3.{u_1} {G : Type u_1} [DivInvMonoid.{u_1} G] (a b c : G) :
  Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a (HDiv.hDiv.{u_1, u_1, u_1} b c))
    (HDiv.hDiv.{u_1, u_1, u_1} (HMul.hMul.{u_1, u_1, u_1} a b) c)
```

## CVQKD.HolevoScore.Score.rescale_upper

```lean
CVQKD.HolevoScore.Score.rescale_upper (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (a b r i ε : ℝ) :
  Eq.{1} ((M.rescale k).upper a b r i ε) (HDiv.hDiv.{0, 0, 0} (M.upper a b r i ε) k)
```

## CVQKD.HolevoScore.Score.rescale_upper_event

```lean
CVQKD.HolevoScore.Score.rescale_upper_event (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ)
  (g : Fin 4 → ℝ) (κ : ℝ) :
  Eq.{1}
    (Set.ofPred.{0} fun z =>
      LT.lt.{0} (HMul.hMul.{0, 0, 0} ((M.rescale k).value g) κ)
        ((M.rescale k).value (CVQKD.Parallel.Probability.empiricalGram n z)))
    (Set.ofPred.{0} fun z =>
      LT.lt.{0} (HMul.hMul.{0, 0, 0} (M.value g) κ) (M.value (CVQKD.Parallel.Probability.empiricalGram n z)))
```

## CVQKD.HolevoScore.Score.rescale_value

```lean
CVQKD.HolevoScore.Score.rescale_value (M : CVQKD.HolevoScore.Score) (k : ℝ) (g : Fin 4 → ℝ) :
  Eq.{1} ((M.rescale k).value g) (HDiv.hDiv.{0, 0, 0} (M.value g) k)
```

## CVQKD.HolevoScore.Score.scale

```lean
CVQKD.HolevoScore.Score.scale (M : CVQKD.HolevoScore.Score) (k : ℝ) : CVQKD.HolevoScore.Score
```

## CVQKD.HolevoScore.Score.scale.eq_1

```lean
CVQKD.HolevoScore.Score.scale.eq_1 (M : CVQKD.HolevoScore.Score) (k : ℝ) :
  Eq.{1} (M.scale k)
    { mA := HMul.hMul.{0, 0, 0} k M.mA, mB := HMul.hMul.{0, 0, 0} k M.mB, qR := HMul.hMul.{0, 0, 0} k M.qR,
      qI := HMul.hMul.{0, 0, 0} k M.qI }
```

## CVQKD.HolevoScore.Score.scale_acceptance

```lean
CVQKD.HolevoScore.Score.scale_acceptance (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ)
  (A B tau : ℝ) : Eq.{1} ((M.scale k).acceptance n A B (HMul.hMul.{0, 0, 0} k tau)) (M.acceptance n A B tau)
```

## CVQKD.HolevoScore.Score.scale_nonzero

```lean
CVQKD.HolevoScore.Score.scale_nonzero (M : CVQKD.HolevoScore.Score) (hne : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.mA M.mB))
  {k : ℝ} (hk : LT.lt.{0} 0 k) : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} (M.scale k).mA (M.scale k).mB)
```

## CVQKD.HolevoScore.Score.scale_psd

```lean
CVQKD.HolevoScore.Score.scale_psd (M : CVQKD.HolevoScore.Score) (hM : M.psd) {k : ℝ} (hk : LE.le.{0} 0 k) :
  (M.scale k).psd
```

## CVQKD.HolevoScore.Score.scale_reconstructionAllowance

```lean
CVQKD.HolevoScore.Score.scale_reconstructionAllowance (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LE.le.{0} 0 k)
  (q : CVQKD.Parallel.Reconciliation.Quantization) (A B : ℝ) :
  Eq.{1} ((M.scale k).reconstructionAllowance q A B) (HMul.hMul.{0, 0, 0} k (M.reconstructionAllowance q A B))
```

## CVQKD.HolevoScore.Score.scale_region

```lean
CVQKD.HolevoScore.Score.scale_region (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LT.lt.{0} 0 k) (n : ℕ) (u tau : ℝ) :
  Eq.{1} ((M.scale k).region n u (HMul.hMul.{0, 0, 0} k tau)) (M.region n u tau)
```

## CVQKD.HolevoScore.Score.scale_rescale

```lean
CVQKD.HolevoScore.Score.scale_rescale (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : Ne.{1} k 0) :
  Eq.{1} ((M.scale k).rescale k) M
```

## CVQKD.HolevoScore.Score.scale_upper

```lean
CVQKD.HolevoScore.Score.scale_upper (M : CVQKD.HolevoScore.Score) {k : ℝ} (hk : LE.le.{0} 0 k) (a b r i ε : ℝ) :
  Eq.{1} ((M.scale k).upper a b r i ε) (HMul.hMul.{0, 0, 0} k (M.upper a b r i ε))
```

## CVQKD.HolevoScore.Score.scale_value

```lean
CVQKD.HolevoScore.Score.scale_value (M : CVQKD.HolevoScore.Score) (k : ℝ) (g : Fin 4 → ℝ) :
  Eq.{1} ((M.scale k).value g) (HMul.hMul.{0, 0, 0} k (M.value g))
```

## CVQKD.HolevoScore.StatisticalTest.mk.congr_simp

```lean
CVQKD.HolevoScore.StatisticalTest.mk.congr_simp {n : ℕ} {hn : Dvd.dvd.{0} 4 n}
  {q : CVQKD.Parallel.Reconciliation.Quantization} (event event✝ : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (e_event : Eq.{1} event event✝) (measurable_event : MeasurableSet.{0} event)
  (invariant : CVQKD.VirtualSymmetry.AcceptanceInvariant n event) (radius radius✝ : ℝ)
  (e_radius : Eq.{1} radius radius✝) (radius_pos : LT.lt.{0} 0 radius)
  (energy_bound :
    ∀ (p : CVQKD.VirtualSymmetry.Records n),
      Membership.mem.{0, 0} event p →
        LE.le.{0}
          (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.1) 2) (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.2) 2))
          radius)
  (bobAccept bobAccept✝ : CVQKD.VirtualSymmetry.Outcome n → Prop) (e_bobAccept : Eq.{1} bobAccept bobAccept✝)
  (measurable_bob : MeasurableSet.{0} (Set.ofPred.{0} fun Y => bobAccept Y))
  (aliceAccept aliceAccept✝ :
    CVQKD.VirtualSymmetry.Outcome n →
      CVQKD.Parallel.Reconciliation.Announcement n q → CVQKD.Parallel.Reconciliation.RawTargets n → Prop)
  (e_aliceAccept : Eq.{1} aliceAccept aliceAccept✝)
  (measurable_alice :
    ∀ (c : CVQKD.Parallel.Reconciliation.Announcement n q) (z : CVQKD.Parallel.Reconciliation.RawTargets n),
      MeasurableSet.{0} (Set.ofPred.{0} fun X => aliceAccept X c z))
  (correct_inclusion :
    ∀ (z : CVQKD.Parallel.Reconciliation.RawTargets n) (p : CVQKD.VirtualSymmetry.Records n),
      bobAccept p.2 →
        aliceAccept p.1 (CVQKD.Parallel.Reconciliation.announce n hn q z p.2) z → Membership.mem.{0, 0} event p) :
  Eq.{1}
    { event := event, measurable_event := measurable_event, invariant := invariant, radius := radius,
      radius_pos := radius_pos, energy_bound := energy_bound, bobAccept := bobAccept, measurable_bob := measurable_bob,
      aliceAccept := aliceAccept, measurable_alice := measurable_alice, correct_inclusion := correct_inclusion }
    { event := event✝, measurable_event := Eq.ndrec.{0, 1} measurable_event e_event,
      invariant := Eq.ndrec.{0, 1} invariant e_event, radius := radius✝,
      radius_pos := Eq.ndrec.{0, 1} radius_pos e_radius,
      energy_bound :=
        Eq.ndrec.{0, 1} (motive := fun event =>
          ∀ (p : CVQKD.VirtualSymmetry.Records n),
            Membership.mem.{0, 0} event p →
              LE.le.{0}
                (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.1) 2)
                  (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.2) 2))
                radius✝)
          (Eq.ndrec.{0, 1} (motive := fun radius =>
            ∀ (p : CVQKD.VirtualSymmetry.Records n),
              Membership.mem.{0, 0} event p →
                LE.le.{0}
                  (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.1) 2)
                    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} p.2) 2))
                  radius)
            energy_bound e_radius)
          e_event,
      bobAccept := bobAccept✝, measurable_bob := Eq.ndrec.{0, 1} measurable_bob e_bobAccept,
      aliceAccept := aliceAccept✝,
      measurable_alice :=
        Eq.ndrec.{0, 1} (motive := fun aliceAccept =>
          ∀ (c : CVQKD.Parallel.Reconciliation.Announcement n q) (z : CVQKD.Parallel.Reconciliation.RawTargets n),
            MeasurableSet.{0} (Set.ofPred.{0} fun X => aliceAccept X c z))
          measurable_alice e_aliceAccept,
      correct_inclusion :=
        Eq.ndrec.{0, 1} (motive := fun event =>
          ∀ (z : CVQKD.Parallel.Reconciliation.RawTargets n) (p : CVQKD.VirtualSymmetry.Records n),
            bobAccept✝ p.2 →
              aliceAccept✝ p.1 (CVQKD.Parallel.Reconciliation.announce n hn q z p.2) z → Membership.mem.{0, 0} event p)
          (Eq.ndrec.{0, 1} (motive := fun bobAccept =>
            ∀ (z : CVQKD.Parallel.Reconciliation.RawTargets n) (p : CVQKD.VirtualSymmetry.Records n),
              bobAccept p.2 →
                aliceAccept✝ p.1 (CVQKD.Parallel.Reconciliation.announce n hn q z p.2) z →
                  Membership.mem.{0, 0} event p)
            (Eq.ndrec.{0, 1} (motive := fun aliceAccept =>
              ∀ (z : CVQKD.Parallel.Reconciliation.RawTargets n) (p : CVQKD.VirtualSymmetry.Records n),
                bobAccept p.2 →
                  aliceAccept p.1 (CVQKD.Parallel.Reconciliation.announce n hn q z p.2) z →
                    Membership.mem.{0, 0} event p)
              correct_inclusion e_aliceAccept)
            e_bobAccept)
          e_event }
```

## CVQKD.HolevoScore.corrSq.eq_1

```lean
CVQKD.HolevoScore.corrSq.eq_1 (g : Fin 4 → ℝ) :
  Eq.{1} (CVQKD.HolevoScore.corrSq g) (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (g 2) 2) (HPow.hPow.{0, 0, 0} (g 3) 2))
```

## CVQKD.HolevoScore.determinant.eq_1

```lean
CVQKD.HolevoScore.determinant.eq_1 (g : Fin 4 → ℝ) :
  Eq.{1} (CVQKD.HolevoScore.determinant g)
    (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} (g 0) (g 1)) (CVQKD.HolevoScore.corrSq g))
```

## CVQKD.HolevoScore.explicitGradient_bob_pos

```lean
CVQKD.HolevoScore.explicitGradient_bob_pos {s : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s) :
  LT.lt.{0} 0 (CVQKD.HolevoScore.explicitGradient s).mB
```

## CVQKD.HolevoScore.gridCeil

```lean
CVQKD.HolevoScore.gridCeil (h x : ℝ) : ℝ
```

## CVQKD.HolevoScore.gridCeil.eq_1

```lean
CVQKD.HolevoScore.gridCeil.eq_1 (h x : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.gridCeil h x) (HMul.hMul.{0, 0, 0} h ↑(Int.ceil.{0} (HDiv.hDiv.{0, 0, 0} x h)))
```

## CVQKD.HolevoScore.gridNearest

```lean
CVQKD.HolevoScore.gridNearest (h x : ℝ) : ℝ
```

## CVQKD.HolevoScore.gridNearest_error

```lean
CVQKD.HolevoScore.gridNearest_error {h : ℝ} (hh : LT.lt.{0} 0 h) (x : ℝ) :
  LE.le.{0} (abs.{0} (HSub.hSub.{0, 0, 0} (CVQKD.HolevoScore.gridNearest h x) x)) (HDiv.hDiv.{0, 0, 0} h 2)
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_1

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2] [NeZero.{u_2} 2] :
  Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_2

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3] [NeZero.{u_2} 3] :
  Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_3

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4] [NeZero.{u_2} 4] :
  Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_4

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_5

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_6

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀} (n : ℤ) :
  Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.HolevoScore.gridNearest_error._simp_1_7

```lean
CVQKD.HolevoScore.gridNearest_error._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R]
  (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.HolevoScore.grid_normalized_global_affine_majorant

```lean
CVQKD.HolevoScore.grid_normalized_global_affine_majorant {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  {h : ℝ} (hh : LT.lt.{0} 0 h) (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) :
  LE.le.{0} (JointHolevoPilot.scalarHolevo g)
    (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.gridCeil h (CVQKD.HolevoScore.explicitIntercept s))
      (HMul.hMul.{0, 0, 0} ((CVQKD.HolevoScore.explicitGradient s).gridRound h).mB
        (((CVQKD.HolevoScore.explicitGradient s).gridRound h).normalized.value g)))
```

## CVQKD.HolevoScore.integrable_and_integral_of_gamma_mgf

```lean
CVQKD.HolevoScore.integrable_and_integral_of_gamma_mgf.{u_1} {Ω : Type u_1} [MeasurableSpace.{u_1} Ω]
  (μ : MeasureTheory.Measure.{u_1} Ω) (X : Ω → ℝ) (n : ℕ)
  (hi :
    ∀ (θ : ℝ), LT.lt.{0} θ 1 → MeasureTheory.Integrable.{0, u_1} (fun z => Real.exp (HMul.hMul.{0, 0, 0} θ (X z))) μ)
  (hm :
    ∀ (θ : ℝ),
      LT.lt.{0} θ 1 →
        Eq.{1} (ProbabilityTheory.mgf.{u_1} X μ θ) (HPow.hPow.{0, 0, 0} (Inv.inv.{0} (HSub.hSub.{0, 0, 0} 1 θ)) n)) :
  MeasureTheory.Integrable.{0, u_1} X μ ∧ Eq.{1} (∫ (z : Ω), X z ∂μ) ↑n
```

## CVQKD.HolevoScore.integral_standardizedLinear

```lean
CVQKD.HolevoScore.integral_standardizedLinear (n : ℕ) (hn : LT.lt.{0} 0 n) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (b : ℂ) :
  MeasureTheory.Integrable.{0, 0} (CVQKD.HolevoScore.standardizedLinear n Λ b)
      (CVQKD.Parallel.Probability.actualRecordLaw n Λ) ∧
    Eq.{1}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.HolevoScore.standardizedLinear n Λ b z ∂CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      ↑n
```

## CVQKD.HolevoScore.integral_standardizedSix

```lean
CVQKD.HolevoScore.integral_standardizedSix (n : ℕ) (hn : LT.lt.{0} 0 n) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (j : Fin 6) :
  MeasureTheory.Integrable.{0, 0} (CVQKD.Parallel.Probability.standardizedSixEnergy n Λ j)
      (CVQKD.Parallel.Probability.actualRecordLaw n Λ) ∧
    Eq.{1}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.Parallel.Probability.standardizedSixEnergy n Λ j z ∂CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      ↑n
```

## CVQKD.HolevoScore.le_gridCeil

```lean
CVQKD.HolevoScore.le_gridCeil {h : ℝ} (hh : LT.lt.{0} 0 h) (x : ℝ) : LE.le.{0} x (CVQKD.HolevoScore.gridCeil h x)
```

## CVQKD.HolevoScore.le_gridCeil._simp_1_2

```lean
CVQKD.HolevoScore.le_gridCeil._simp_1_2.{u_1} {G : Type u_1} [DivInvMonoid.{u_1} G] (a b c : G) :
  Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a (HDiv.hDiv.{u_1, u_1, u_1} b c))
    (HDiv.hDiv.{u_1, u_1, u_1} (HMul.hMul.{u_1, u_1, u_1} a b) c)
```

## CVQKD.HolevoScore.normalizedGridThreshold

```lean
CVQKD.HolevoScore.normalizedGridThreshold (h k μ κPlus bRec : ℝ) : ℝ
```

## CVQKD.HolevoScore.normalizedGridThreshold_bound

```lean
CVQKD.HolevoScore.normalizedGridThreshold_bound {h k : ℝ} (hh : LT.lt.{0} 0 h) (hk : LT.lt.{0} 0 k) (μ κPlus bRec : ℝ) :
  LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} μ κPlus) bRec)
    (CVQKD.HolevoScore.normalizedGridThreshold h k μ κPlus bRec)
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact {k : ℝ} (hk : LT.lt.{0} 0 k) (h μ κPlus bRec : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.normalizedGridThreshold h k (HDiv.hDiv.{0, 0, 0} μ k) κPlus (HDiv.hDiv.{0, 0, 0} bRec k))
    (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.gridCeil h (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} μ κPlus) bRec)) k)
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_1

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2]
  [NeZero.{u_2} 2] : Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_2

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3]
  [NeZero.{u_2} 3] : Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_3

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4]
  [NeZero.{u_2} 4] : Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_4

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_5

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_6

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀}
  (n : ℤ) : Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_7

```lean
CVQKD.HolevoScore.normalizedGridThreshold_exact._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R]
  [CharZero.{u_1} R] (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.HolevoScore.normalized_global_affine_majorant

```lean
CVQKD.HolevoScore.normalized_global_affine_majorant {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) :
  LE.le.{0} (JointHolevoPilot.scalarHolevo g)
    (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.explicitIntercept s)
      (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.explicitGradient s).mB
        ((CVQKD.HolevoScore.explicitGradient s).normalized.value g)))
```

## CVQKD.HolevoScore.normalized_holevo_cap

```lean
CVQKD.HolevoScore.normalized_holevo_cap (c k tau κ : ℝ) (hk : LT.lt.{0} 0 k) :
  Eq.{1} (HAdd.hAdd.{0, 0, 0} c (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} k (HDiv.hDiv.{0, 0, 0} tau k)) κ))
    (HAdd.hAdd.{0, 0, 0} c (HDiv.hDiv.{0, 0, 0} tau κ))
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_1

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2]
  [NeZero.{u_2} 2] : Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_2

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3]
  [NeZero.{u_2} 3] : Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_3

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4]
  [NeZero.{u_2} 4] : Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_4

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_5

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_6

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀} (n : ℤ) :
  Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.HolevoScore.normalized_holevo_cap._simp_1_7

```lean
CVQKD.HolevoScore.normalized_holevo_cap._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R]
  (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.HolevoScore.normalized_region_holevo_bound

```lean
CVQKD.HolevoScore.normalized_region_holevo_bound {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (M : CVQKD.HolevoScore.Score) (c : ℝ) (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept s) c)
  (hround : (M.difference (CVQKD.HolevoScore.explicitGradient s)).psd) (n : ℕ) (u tau chiBar : ℝ)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} M.mB tau) (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (hg : Membership.mem.{0, 0} (M.normalized.region n u tau) g) : LE.le.{0} (JointHolevoPilot.scalarHolevo g) chiBar
```

## CVQKD.HolevoScore.normalized_rounded_global_affine_majorant

```lean
CVQKD.HolevoScore.normalized_rounded_global_affine_majorant {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (M : CVQKD.HolevoScore.Score) (c : ℝ) (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept s) c)
  (hround : (M.difference (CVQKD.HolevoScore.explicitGradient s)).psd)
  (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) :
  LE.le.{0} (JointHolevoPilot.scalarHolevo g) (HAdd.hAdd.{0, 0, 0} c (HMul.hMul.{0, 0, 0} M.mB (M.normalized.value g)))
```

## CVQKD.HolevoScore.referenceCoefficient.eq_1

```lean
CVQKD.HolevoScore.referenceCoefficient.eq_1 (s : Fin 4 → ℝ) (j : Fin 4) (θ : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.referenceCoefficient s j θ)
    (Matrix.vecCons.{0}
      (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.referenceWeight s θ) (CVQKD.HolevoScore.corrSq s))
        (HPow.hPow.{0, 0, 0} (HSub.hSub.{0, 0, 0} (s 0) θ) 2))
      (Matrix.vecCons.{0} (CVQKD.HolevoScore.referenceWeight s θ)
        (Matrix.vecCons.{0}
          (HDiv.hDiv.{0, 0, 0}
            (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (-2) (CVQKD.HolevoScore.referenceWeight s θ)) (s 2))
            (HSub.hSub.{0, 0, 0} (s 0) θ))
          (Matrix.vecCons.{0}
            (HDiv.hDiv.{0, 0, 0}
              (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} (-2) (CVQKD.HolevoScore.referenceWeight s θ)) (s 3))
              (HSub.hSub.{0, 0, 0} (s 0) θ))
            Matrix.vecEmpty.{0})))
      j)
```

## CVQKD.HolevoScore.residualMean

```lean
CVQKD.HolevoScore.residualMean (a : ℂ) (δ : ℝ) (g : Fin 4 → ℝ) : ℝ
```

## CVQKD.HolevoScore.residualMean._proof_1

```lean
CVQKD.HolevoScore.residualMean._proof_1 : NeZero.{0} (HAdd.hAdd.{0, 0, 0} 3 1)
```

## CVQKD.HolevoScore.residualMean.eq_1

```lean
CVQKD.HolevoScore.residualMean.eq_1 (a : ℂ) (δ : ℝ) (g : Fin 4 → ℝ) :
  Eq.{1} (CVQKD.HolevoScore.residualMean a δ g)
    (HAdd.hAdd.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0} (g 1) (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} a) 2) (g 0)))
        (HMul.hMul.{0, 0, 0} 2 (HMul.hMul.{0, 0, 0} ((starRingEnd.{0} ℂ) a) { re := g 2, im := g 3 }).re))
      (HMul.hMul.{0, 0, 0} δ (g 0)))
```

## CVQKD.HolevoScore.residualMean_channel

```lean
CVQKD.HolevoScore.residualMean_channel (a b : ℂ) (δ sA noise : ℝ) :
  Eq.{1}
    (CVQKD.HolevoScore.residualMean a δ
      (Matrix.vecCons.{0} sA
        (Matrix.vecCons.{0}
          (HAdd.hAdd.{0, 0, 0} noise (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} b) 2) sA))
          (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} b.re sA)
            (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} b.im sA) Matrix.vecEmpty.{0})))))
    (HAdd.hAdd.{0, 0, 0} noise
      (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} δ (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} a b)) 2))
        sA))
```

## CVQKD.HolevoScore.residualMean_matched_channel

```lean
CVQKD.HolevoScore.residualMean_matched_channel (a : ℂ) (δ sA noise : ℝ) :
  Eq.{1}
    (CVQKD.HolevoScore.residualMean a δ
      (Matrix.vecCons.{0} sA
        (Matrix.vecCons.{0}
          (HAdd.hAdd.{0, 0, 0} noise (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} a) 2) sA))
          (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} a.re sA)
            (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} a.im sA) Matrix.vecEmpty.{0})))))
    (HAdd.hAdd.{0, 0, 0} noise (HMul.hMul.{0, 0, 0} δ sA))
```

## CVQKD.HolevoScore.residualScore

```lean
CVQKD.HolevoScore.residualScore (a : ℂ) (δ : ℝ) : CVQKD.HolevoScore.Score
```

## CVQKD.HolevoScore.residualScore.eq_1

```lean
CVQKD.HolevoScore.residualScore.eq_1 (a : ℂ) (δ : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.residualScore a δ)
    { mA := HAdd.hAdd.{0, 0, 0} δ (HPow.hPow.{0, 0, 0} (Norm.norm.{0} a) 2), mB := 1,
      qR := HMul.hMul.{0, 0, 0} (-2) a.re, qI := HMul.hMul.{0, 0, 0} (-2) a.im }
```

## CVQKD.HolevoScore.residualScore_empirical

```lean
CVQKD.HolevoScore.residualScore_empirical (n : ℕ) (a : ℂ) (δ : ℝ) (X Y : CVQKD.VirtualSymmetry.Outcome n) :
  Eq.{1} ((CVQKD.HolevoScore.residualScore a δ).value (CVQKD.Parallel.Reconciliation.empiricalGram n X Y))
    (CVQKD.HolevoScore.residualStatistic n a δ X Y)
```

## CVQKD.HolevoScore.residualScore_psd

```lean
CVQKD.HolevoScore.residualScore_psd (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) : (CVQKD.HolevoScore.residualScore a δ).psd
```

## CVQKD.HolevoScore.residualScore_value

```lean
CVQKD.HolevoScore.residualScore_value (a : ℂ) (δ : ℝ) (g : Fin 4 → ℝ) :
  Eq.{1} ((CVQKD.HolevoScore.residualScore a δ).value g) (CVQKD.HolevoScore.residualMean a δ g)
```

## CVQKD.HolevoScore.residualStatistic

```lean
CVQKD.HolevoScore.residualStatistic (n : ℕ) (a : ℂ) (δ : ℝ) (X Y : CVQKD.VirtualSymmetry.Outcome n) : ℝ
```

## CVQKD.HolevoScore.residualStatistic.eq_1

```lean
CVQKD.HolevoScore.residualStatistic.eq_1 (n : ℕ) (a : ℂ) (δ : ℝ) (X Y : CVQKD.VirtualSymmetry.Outcome n) :
  Eq.{1} (CVQKD.HolevoScore.residualStatistic n a δ X Y)
    (HDiv.hDiv.{0, 0, 0}
      (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} Y (HSMul.hSMul.{0, 0, 0} a X))) 2)
        (HMul.hMul.{0, 0, 0} δ (HPow.hPow.{0, 0, 0} (Norm.norm.{0} X) 2)))
      ↑n)
```

## CVQKD.HolevoScore.residual_actual_channel_mean

```lean
CVQKD.HolevoScore.residual_actual_channel_mean (a b : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (sA noise : ℝ)
  (hchannel :
    Eq.{1} (CVQKD.Parallel.Probability.componentParameters Λ)
      (Matrix.vecCons.{0} sA
        (Matrix.vecCons.{0}
          (HAdd.hAdd.{0, 0, 0} noise (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} b) 2) sA))
          (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} b.re sA)
            (Matrix.vecCons.{0} (HMul.hMul.{0, 0, 0} b.im sA) Matrix.vecEmpty.{0}))))) :
  Eq.{1}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2 ∂CVQKD.Parallel.Probability.actualRecordLaw n Λ)
    (HAdd.hAdd.{0, 0, 0} noise
      (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} δ (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (HSub.hSub.{0, 0, 0} a b)) 2))
        sA))
```

## CVQKD.HolevoScore.residual_actual_lower_tail

```lean
CVQKD.HolevoScore.residual_actual_lower_tail (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) {u : ℝ}
  (hu : LT.lt.{0} 0 u) :
  LE.le.{0}
    (MeasureTheory.Measure.real.{0} (CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      (Set.ofPred.{0} fun z =>
        LT.lt.{0} (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2)
          (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.residualMean a δ (CVQKD.Parallel.Probability.componentParameters Λ))
            (CVQKD.Parallel.Probability.kappaMinus n u))))
    (Real.exp (Neg.neg.{0} u))
```

## CVQKD.HolevoScore.residual_actual_mean

```lean
CVQKD.HolevoScore.residual_actual_mean (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) :
  MeasureTheory.Integrable.{0, 0} (fun z => CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2)
      (CVQKD.Parallel.Probability.actualRecordLaw n Λ) ∧
    Eq.{1}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2 ∂CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      (CVQKD.HolevoScore.residualMean a δ (CVQKD.Parallel.Probability.componentParameters Λ))
```

## CVQKD.HolevoScore.residual_actual_upper_tail

```lean
CVQKD.HolevoScore.residual_actual_upper_tail (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) {v : ℝ}
  (hv : LT.lt.{0} 0 v) :
  LE.le.{0}
    (MeasureTheory.Measure.real.{0} (CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      (Set.ofPred.{0} fun z =>
        LT.lt.{0}
          (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.residualMean a δ (CVQKD.Parallel.Probability.componentParameters Λ))
            (CVQKD.Parallel.Probability.kappaPlus n v))
          (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2)))
    (Real.exp (Neg.neg.{0} v))
```

## CVQKD.HolevoScore.rounded_bob_pos

```lean
CVQKD.HolevoScore.rounded_bob_pos {s : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (M : CVQKD.HolevoScore.Score) (hround : (M.difference (CVQKD.HolevoScore.explicitGradient s)).psd) : LT.lt.{0} 0 M.mB
```

## CVQKD.HolevoScore.scaled_region_holevo_bound

```lean
CVQKD.HolevoScore.scaled_region_holevo_bound {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (M : CVQKD.HolevoScore.Score) (k : ℝ) (hk : LT.lt.{0} 0 k) (c : ℝ)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept s) c)
  (hround : ((M.scale k).difference (CVQKD.HolevoScore.explicitGradient s)).psd) (n : ℕ) (u tau chiBar : ℝ)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} k tau) (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (hg : Membership.mem.{0, 0} (M.region n u tau) g) : LE.le.{0} (JointHolevoPilot.scalarHolevo g) chiBar
```

## CVQKD.Operator.normalizingMass.eq_1

```lean
CVQKD.Operator.normalizingMass.eq_1 (n : ℕ) (η : ℝ) :
  Eq.{1} (CVQKD.Operator.normalizingMass n η)
    (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} (CVQKD.Gaussian.aN n) 12)
      (HPow.hPow.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} η (HSub.hSub.{0, 0, 0} 1 η)) 4))
```

## CVQKD.Security.blockNorm_sub_copyKey_diagonal

```lean
CVQKD.Security.blockNorm_sub_copyKey_diagonal.{u_1, u_2} {Z : Type u_1} {E : Type u_2} [Fintype.{u_1} Z]
  [DecidableEq.{u_1 + 1} Z] [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  (ρ : Prod.{u_1, u_1} Z Z → CVQKD.TraceClass.HermitianTC.{u_2} E)
  (hρ : ∀ (ab : Prod.{u_1, u_1} Z Z), CVQKD.TraceClass.HermitianTC.Positive.{u_2} (ρ ab)) :
  Eq.{1}
    (CVQKD.Parallel.Extraction.blockNorm.{u_1, u_2} fun ab =>
      HSub.hSub.{u_2, u_2, u_2} (ρ ab) (CVQKD.Security.copyKey.{u_1, u_2} (fun z => ρ (Prod.mk.{u_1, u_1} z z)) ab))
    (CVQKD.Security.mismatchMass.{u_1, u_2} ρ)
```

## CVQKD.TraceClass.HermitianTC.realTrace.eq_1

```lean
CVQKD.TraceClass.HermitianTC.realTrace.eq_1.{u_1} {H : Type u_1} [NormedAddCommGroup.{u_1} H]
  [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] :
  Eq.{u_1 + 1} CVQKD.TraceClass.HermitianTC.realTrace.{u_1}
    (Complex.reLm ∘ₗ ↑ℝ CVQKD.TraceClass.trace.{u_1} ∘ₗ CVQKD.TraceClass.HermitianTC.toTC.{u_1})
```

## CVQKD.V035.JointRecordResource

```lean
CVQKD.V035.JointRecordResource.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E] [InnerProductSpace.{0, u_1} ℂ E]
  [CompleteSpace.{u_1} E] (n : ℕ) (η C d : ℝ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (Ω : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} E) : Prop
```

## CVQKD.V035.JointRecordResource._proof_1

```lean
CVQKD.V035.JointRecordResource._proof_1 (n : ℕ) :
  MeasureTheory.OuterMeasureClass.{0, 0} (MeasureTheory.Measure.{0} (CVQKD.VirtualSymmetry.Records n))
    (CVQKD.VirtualSymmetry.Records n)
```

## CVQKD.V035.JointRecordResource._proof_2

```lean
CVQKD.V035.JointRecordResource._proof_2 :
  MeasureTheory.OuterMeasureClass.{0, 0} (MeasureTheory.Measure.{0} CVQKD.Fock.ParameterMatrix)
    CVQKD.Fock.ParameterMatrix
```

## CVQKD.V035.JointRecordResource._proof_3

```lean
CVQKD.V035.JointRecordResource._proof_3 (n : ℕ) : Module.Finite.{0, 0} ℝ (WithLp.{0} 2 (Fin n → ℂ))
```

## CVQKD.V035.JointRecordResource._proof_4

```lean
CVQKD.V035.JointRecordResource._proof_4 (n : ℕ) : BorelSpace.{0} (PiLp.{0, 0} 2 fun x => ℂ)
```

## CVQKD.V035.JointRecordResource._proof_5

```lean
CVQKD.V035.JointRecordResource._proof_5 (n : ℕ) :
  MeasureTheory.OuterMeasureClass.{0, 0} (MeasureTheory.Measure.{0} (CVQKD.VirtualSymmetry.Outcome n))
    (CVQKD.VirtualSymmetry.Outcome n)
```

## CVQKD.V035.JointRecordResource._proof_6

```lean
CVQKD.V035.JointRecordResource._proof_6.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E] : ContinuousAdd.{u_1} E
```

## CVQKD.V035.JointRecordResource._proof_7

```lean
CVQKD.V035.JointRecordResource._proof_7.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : SMulCommClass.{0, 0, u_1} ℂ ℝ E
```

## CVQKD.V035.JointRecordResource._proof_8

```lean
CVQKD.V035.JointRecordResource._proof_8.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : ContinuousConstSMul.{0, u_1} ℝ E
```

## CVQKD.V035.JointRecordResource._proof_9

```lean
CVQKD.V035.JointRecordResource._proof_9.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : ContinuousConstSMul.{0, u_1} ℝ E
```

## CVQKD.V035.JointRecordResource.congr_simp

```lean
CVQKD.V035.JointRecordResource.congr_simp.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] (n : ℕ) (η η✝ : ℝ) (e_η : Eq.{1} η η✝) (C C✝ : ℝ)
  (e_C : Eq.{1} C C✝) (d d✝ : ℝ) (e_d : Eq.{1} d d✝) (A A✝ : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (e_A : Eq.{1} A A✝) (Ω Ω✝ : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} E)
  (e_Ω : Eq.{u_1 + 1} Ω Ω✝) :
  Eq.{1} (CVQKD.V035.JointRecordResource.{u_1} n η C d A Ω) (CVQKD.V035.JointRecordResource.{u_1} n η✝ C✝ d✝ A✝ Ω✝)
```

## CVQKD.V035.Protocol

```lean
CVQKD.V035.Protocol.{u_1} (n m r : ℕ) (q : CVQKD.Parallel.Reconciliation.Quantization) (V : Type u_1)
  [Fintype.{u_1} V] : Type u_1
```

## CVQKD.V035.Protocol._sizeOf_1

```lean
CVQKD.V035.Protocol._sizeOf_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  {inst✝ : Fintype.{u_1} V} [SizeOf.{u_1 + 1} V] (t : CVQKD.V035.Protocol.{u_1} n m r q V) : ℕ
```

## CVQKD.V035.Protocol._sizeOf_inst

```lean
CVQKD.V035.Protocol._sizeOf_inst.{u_1} (n m r : ℕ) (q : CVQKD.Parallel.Reconciliation.Quantization) (V : Type u_1)
  {inst✝ : Fintype.{u_1} V} [SizeOf.{u_1 + 1} V] : SizeOf.{u_1 + 1} (CVQKD.V035.Protocol.{u_1} n m r q V)
```

## CVQKD.V035.Protocol.bob_eq_one

```lean
CVQKD.V035.Protocol.bob_eq_one.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (self : CVQKD.V035.Protocol.{u_1} n m r q V) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} self)).mB 1
```

## CVQKD.V035.Protocol.casesOn

```lean
CVQKD.V035.Protocol.casesOn.{u, u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] {motive : CVQKD.V035.Protocol.{u_1} n m r q V → Sort u} (t : CVQKD.V035.Protocol.{u_1} n m r q V)
  (mk :
    (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) →
      (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) →
        motive (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one)) :
  motive t
```

## CVQKD.V035.Protocol.ctorIdx

```lean
CVQKD.V035.Protocol.ctorIdx.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  {inst✝ : Fintype.{u_1} V} : CVQKD.V035.Protocol.{u_1} n m r q V → ℕ
```

## CVQKD.V035.Protocol.data

```lean
CVQKD.V035.Protocol.data.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (self : CVQKD.V035.Protocol.{u_1} n m r q V) : CVQKD.HolevoScore.Protocol.{u_1} n m r q V
```

## CVQKD.V035.Protocol.mk

```lean
CVQKD.V035.Protocol.mk.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) : CVQKD.V035.Protocol.{u_1} n m r q V
```

## CVQKD.V035.Protocol.mk._flat_ctor

```lean
CVQKD.V035.Protocol.mk._flat_ctor.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) : CVQKD.V035.Protocol.{u_1} n m r q V
```

## CVQKD.V035.Protocol.mk.inj

```lean
CVQKD.V035.Protocol.mk.inj.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  {inst✝ : Fintype.{u_1} V} {data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V}
  {bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1}
  {data✝ : CVQKD.HolevoScore.Protocol.{u_1} n m r q V}
  {bob_eq_one✝ : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data✝).mB 1} :
  Eq.{u_1 + 1} (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one) (CVQKD.V035.Protocol.mk.{u_1} data✝ bob_eq_one✝) →
    Eq.{u_1 + 1} data data✝
```

## CVQKD.V035.Protocol.mk.injEq

```lean
CVQKD.V035.Protocol.mk.injEq.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1)
  (data✝ : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (bob_eq_one✝ : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data✝).mB 1) :
  Eq.{1} (Eq.{u_1 + 1} (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one) (CVQKD.V035.Protocol.mk.{u_1} data✝ bob_eq_one✝))
    (Eq.{u_1 + 1} data data✝)
```

## CVQKD.V035.Protocol.mk.noConfusion

```lean
CVQKD.V035.Protocol.mk.noConfusion.{u, u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  {inst✝ : Fintype.{u_1} V} {P : Sort u} {data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V}
  {bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1}
  {data' : CVQKD.HolevoScore.Protocol.{u_1} n m r q V}
  {bob_eq_one' : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data').mB 1}
  (eq : Eq.{u_1 + 1} (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one) (CVQKD.V035.Protocol.mk.{u_1} data' bob_eq_one'))
  (k : HEq.{u_1 + 1} data data' → P) : P
```

## CVQKD.V035.Protocol.mk.sizeOf_spec

```lean
CVQKD.V035.Protocol.mk.sizeOf_spec.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] [SizeOf.{u_1 + 1} V] (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) :
  Eq.{1} (SizeOf.sizeOf.{u_1 + 1} (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one))
    (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (SizeOf.sizeOf.{u_1 + 1} data)) (SizeOf.sizeOf.{0} bob_eq_one))
```

## CVQKD.V035.Protocol.noConfusion

```lean
CVQKD.V035.Protocol.noConfusion.{u, u_1} {P : Sort u} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} {inst✝ : Fintype.{u_1} V} {t : CVQKD.V035.Protocol.{u_1} n m r q V} {n' m' r' : ℕ}
  {q' : CVQKD.Parallel.Reconciliation.Quantization} {V' : Type u_1} {inst'✝ : Fintype.{u_1} V'}
  {t' : CVQKD.V035.Protocol.{u_1} n' m' r' q' V'} (eq_1 : Eq.{1} n n') (eq_2 : Eq.{1} m m') (eq_3 : Eq.{1} r r')
  (eq_4 : Eq.{1} q q') (eq_5 : Eq.{u_1 + 2} V V') (eq_6 : HEq.{u_1 + 1} inst✝ inst'✝) (eq_7 : HEq.{u_1 + 1} t t') :
  CVQKD.V035.Protocol.noConfusionType.{u, u_1} P t t'
```

## CVQKD.V035.Protocol.noConfusionType

```lean
CVQKD.V035.Protocol.noConfusionType.{u, u_1} (P : Sort u) {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (t : CVQKD.V035.Protocol.{u_1} n m r q V) {n' m' r' : ℕ}
  {q' : CVQKD.Parallel.Reconciliation.Quantization} {V' : Type u_1} [Fintype.{u_1} V']
  (t' : CVQKD.V035.Protocol.{u_1} n' m' r' q' V') : Sort u
```

## CVQKD.V035.Protocol.ofWeighted

```lean
CVQKD.V035.Protocol.ofWeighted.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) : CVQKD.V035.Protocol.{u_1} n m r q V
```

## CVQKD.V035.Protocol.ofWeighted._proof_1

```lean
CVQKD.V035.Protocol.ofWeighted._proof_1.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} P).normalized.mB 1
```

## CVQKD.V035.Protocol.ofWeighted_toKernel

```lean
CVQKD.V035.Protocol.ofWeighted_toKernel.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) :
  Eq.{u_1 + 1}
    (CVQKD.HolevoScore.Protocol.toKernel.{u_1}
      (CVQKD.V035.Protocol.data.{u_1} (CVQKD.V035.Protocol.ofWeighted.{u_1} P hB)))
    (CVQKD.HolevoScore.Protocol.toKernel.{u_1} P)
```

## CVQKD.V035.Protocol.penalty_nonneg

```lean
CVQKD.V035.Protocol.penalty_nonneg.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) :
  LE.le.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).penalty
```

## CVQKD.V035.Protocol.rec

```lean
CVQKD.V035.Protocol.rec.{u, u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] {motive : CVQKD.V035.Protocol.{u_1} n m r q V → Sort u}
  (mk :
    (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) →
      (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) →
        motive (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one))
  (t : CVQKD.V035.Protocol.{u_1} n m r q V) : motive t
```

## CVQKD.V035.Protocol.recOn

```lean
CVQKD.V035.Protocol.recOn.{u, u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] {motive : CVQKD.V035.Protocol.{u_1} n m r q V → Sort u} (t : CVQKD.V035.Protocol.{u_1} n m r q V)
  (mk :
    (data : CVQKD.HolevoScore.Protocol.{u_1} n m r q V) →
      (bob_eq_one : Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} data).mB 1) →
        motive (CVQKD.V035.Protocol.mk.{u_1} data bob_eq_one)) :
  motive t
```

## CVQKD.V035.Protocol.score_eq_residual

```lean
CVQKD.V035.Protocol.score_eq_residual.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) :
  Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
    (CVQKD.HolevoScore.residualScore
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).prediction
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).penalty)
```

## CVQKD.V035.Protocol.score_statistic

```lean
CVQKD.V035.Protocol.score_statistic.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1}
  [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (X Y : CVQKD.VirtualSymmetry.Outcome n) :
  Eq.{1}
    ((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).value
      (CVQKD.Parallel.Reconciliation.empiricalGram n X Y))
    (CVQKD.HolevoScore.residualStatistic n
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).prediction
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).penalty X Y)
```

## CVQKD.V035.WitnessedMinEntropyBound

```lean
CVQKD.V035.WitnessedMinEntropyBound.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] {Z : Type u_2} {Q : Type u_3} [Fintype.{u_3} Q]
  (w : Prod.{u_2, u_3} Z Q → CVQKD.TraceClass.HermitianTC.{u_1} E) (h : ℝ) : Prop
```

## CVQKD.V035.WitnessedMinEntropyBound._proof_1

```lean
CVQKD.V035.WitnessedMinEntropyBound._proof_1.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E] : ContinuousAdd.{u_1} E
```

## CVQKD.V035.WitnessedMinEntropyBound._proof_2

```lean
CVQKD.V035.WitnessedMinEntropyBound._proof_2.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : SMulCommClass.{0, 0, u_1} ℂ ℝ E
```

## CVQKD.V035.WitnessedMinEntropyBound._proof_3

```lean
CVQKD.V035.WitnessedMinEntropyBound._proof_3.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : ContinuousConstSMul.{0, u_1} ℝ E
```

## CVQKD.V035.WitnessedMinEntropyBound._proof_4

```lean
CVQKD.V035.WitnessedMinEntropyBound._proof_4.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] : ContinuousConstSMul.{0, u_1} ℝ E
```

## CVQKD.V035.WitnessedMinEntropyBound._proof_5

```lean
CVQKD.V035.WitnessedMinEntropyBound._proof_5 : (HAdd.hAdd.{0, 0, 0} 1 1).AtLeastTwo
```

## CVQKD.V035.actualFrameError_nonneg

```lean
CVQKD.V035.actualFrameError_nonneg (n cutoff : ℕ) (hn : LE.le.{0} 4 n) (η : ℝ) (hη0 : LE.le.{0} 0 η)
  (hη1 : LE.le.{0} η 1) : LE.le.{0} 0 (CVQKD.Operator.errorBound n cutoff η)
```

## CVQKD.V035.actual_joint_record_resource

```lean
CVQKD.V035.actual_joint_record_resource.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.HolevoScore.Protocol.{u_2} n m r q V) [Nontrivial.{u_1} E] (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ)
  (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2))
  (hchi :
    ∀ (Λ : CVQKD.Fock.ParameterMatrix),
      Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))) →
        Membership.mem.{0, 0}
            ((CVQKD.HolevoScore.Protocol.score.{u_2} P).region n u (CVQKD.HolevoScore.Protocol.tau.{u_2} P))
            (CVQKD.Parallel.Probability.componentParameters Λ) →
          LE.le.{0} (CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ) chiBar)
  (ρ :
    CVQKD.TraceClass.HermitianTC.{u_1}
      ↥(CVQKD.Purification.EveSpace.{0, u_1} (CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) E))
  (hρ : CVQKD.TraceClass.HermitianTC.Positive.{u_1} ρ)
  (htrace : LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_1} ρ) 1) :
  CVQKD.V035.JointRecordResource.{u_1} n η
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t)))
    (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} P) (CVQKD.HolevoScore.Protocol.B.{u_2} P) t
      u)
    (CVQKD.HolevoScore.KernelProtocol.test.{u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_2} P)).event
    (CVQKD.Heterodyne.rawDensity.{u_1} n ρ)
```

## CVQKD.V035.component_error_polynomial_bound

```lean
CVQKD.V035.component_error_polynomial_bound (n cutoff : ℕ) (hn : LE.le.{0} 4 n) (η δ t u : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (herr : LE.le.{0} (CVQKD.Operator.errorBound n cutoff η) (1 / 2))
  (ht : LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) t)
  (hu : LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) u) :
  LE.le.{0}
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (Max.max.{0} (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} t))) (Real.exp (Neg.neg.{0} u))))
    (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 (CVQKD.V035.framePolynomialConstant η))
      (HPow.hPow.{0, 0, 0} (↑n) (Neg.neg.{0} δ)))
```

## CVQKD.V035.component_error_polynomial_bound._proof_1_1

```lean
CVQKD.V035.component_error_polynomial_bound._proof_1_1 (n : ℕ) (hn : LE.le.{0} 4 n) : ¬LT.lt.{0} 0 n → False
```

## CVQKD.V035.component_error_tendsto_zero

```lean
CVQKD.V035.component_error_tendsto_zero (cutoff : ℕ → ℕ) (t u : ℕ → ℝ) (η δ : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (hδ : LT.lt.{0} 0 δ)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2))
  (ht : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) (t n))
  (hu : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) (u n)) :
  Filter.Tendsto.{0, 0}
    (fun n =>
      HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n (cutoff n) η)
        (Max.max.{0} (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} (t n)))) (Real.exp (Neg.neg.{0} (u n)))))
    Filter.atTop.{0} (nhds.{0} 0)
```

## CVQKD.V035.component_reduction_error_tendsto_zero

```lean
CVQKD.V035.component_reduction_error_tendsto_zero (cutoff : ℕ → ℕ) (t u : ℕ → ℝ) (η δ : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (hδ : LT.lt.{0} 0 δ)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2))
  (ht : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) (t n))
  (hu : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (HMul.hMul.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 4 δ) (Real.log ↑n)) (u n)) :
  Filter.Tendsto.{0, 0}
    (fun n =>
      HMul.hMul.{0, 0, 0} 2
        √(HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n (cutoff n) η)
            (Max.max.{0} (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} (t n)))) (Real.exp (Neg.neg.{0} (u n))))))
    Filter.atTop.{0} (nhds.{0} 0)
```

## CVQKD.V035.cptp_joint_record_resource

```lean
CVQKD.V035.cptp_joint_record_resource.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.HolevoScore.Protocol.{u_2} n m r q V) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_1} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2))
  (hchi :
    ∀ (Λ : CVQKD.Fock.ParameterMatrix),
      Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))) →
        Membership.mem.{0, 0}
            ((CVQKD.HolevoScore.Protocol.score.{u_2} P).region n u (CVQKD.HolevoScore.Protocol.tau.{u_2} P))
            (CVQKD.Parallel.Probability.componentParameters Λ) →
          LE.le.{0} (CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ) chiBar) :
  CVQKD.V035.JointRecordResource.{u_1} n η
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t)))
    (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} P) (CVQKD.HolevoScore.Protocol.B.{u_2} P) t
      u)
    (CVQKD.HolevoScore.KernelProtocol.test.{u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_2} P)).event
    (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack)
```

## CVQKD.V035.cptp_joint_record_resource_of_affine

```lean
CVQKD.V035.cptp_joint_record_resource_of_affine.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.HolevoScore.Protocol.{u_2} n m r q V) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_1} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar c : ℝ) (ht : LT.lt.{0} 0 t)
  (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2))
  (hglobal :
    ∀ (g : Fin 4 → ℝ),
      Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g →
        LE.le.{0} (JointHolevoPilot.scalarHolevo g)
          (HAdd.hAdd.{0, 0, 0} c ((CVQKD.HolevoScore.Protocol.score.{u_2} P).value g)))
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.Protocol.tau.{u_2} P) (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  CVQKD.V035.JointRecordResource.{u_1} n η
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t)))
    (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} P) (CVQKD.HolevoScore.Protocol.B.{u_2} P) t
      u)
    (CVQKD.HolevoScore.KernelProtocol.test.{u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_2} P)).event
    (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack)
```

## CVQKD.V035.cptp_joint_record_resource_of_rounded_tangent

```lean
CVQKD.V035.cptp_joint_record_resource_of_rounded_tangent.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  (P : CVQKD.HolevoScore.Protocol.{u_2} n m r q V) (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_1} n E) (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (c : ℝ)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround : ((CVQKD.HolevoScore.Protocol.score.{u_2} P).difference (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0} (CVQKD.HolevoScore.Protocol.tau.{u_2} P) (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  CVQKD.V035.JointRecordResource.{u_1} n η
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t)))
    (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_2} P) (CVQKD.HolevoScore.Protocol.B.{u_2} P) t
      u)
    (CVQKD.HolevoScore.KernelProtocol.test.{u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_2} P)).event
    (CVQKD.Channels.mixedPMDensity.{u_1} n sourceParameter attack)
```

## CVQKD.V035.deFinettiCoefficient_isBigO

```lean
CVQKD.V035.deFinettiCoefficient_isBigO (cutoff : ℕ → ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2)) :
  Asymptotics.IsBigO.{0, 0, 0} Filter.atTop.{0} (fun n => CVQKD.VirtualSymmetry.deFinettiCoefficient n (cutoff n) η)
    fun n => HPow.hPow.{0, 0, 0} (↑n) 4
```

## CVQKD.V035.deFinettiCoefficient_lower

```lean
CVQKD.V035.deFinettiCoefficient_lower (n cutoff : ℕ) (hn : LE.le.{0} 4 n) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) :
  LE.le.{0} (HPow.hPow.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} η (HSub.hSub.{0, 0, 0} 1 η)) 4)
    (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
```

## CVQKD.V035.deFinettiCoefficient_polynomial_bound

```lean
CVQKD.V035.deFinettiCoefficient_polynomial_bound (n cutoff : ℕ) (hn : LE.le.{0} 4 n) (η : ℝ)
  (herr : LE.le.{0} (CVQKD.Operator.errorBound n cutoff η) (1 / 2)) :
  LE.le.{0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
    (HMul.hMul.{0, 0, 0} (CVQKD.V035.framePolynomialConstant η) (HPow.hPow.{0, 0, 0} (↑n) 4))
```

## CVQKD.V035.deltaFin_div_tendsto_zero_of_sublinear

```lean
CVQKD.V035.deltaFin_div_tendsto_zero_of_sublinear (cutoff : ℕ → ℕ) (t : ℕ → ℝ) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2))
  (ht : Filter.Tendsto.{0, 0} (fun n => HDiv.hDiv.{0, 0, 0} (t n) ↑n) Filter.atTop.{0} (nhds.{0} 0)) :
  Filter.Tendsto.{0, 0} (fun n => HDiv.hDiv.{0, 0, 0} (CVQKD.Batched.deltaFin n (cutoff n) η (t n)) ↑n) Filter.atTop.{0}
    (nhds.{0} 0)
```

## CVQKD.V035.deltaFin_logarithmic_div_tendsto_zero

```lean
CVQKD.V035.deltaFin_logarithmic_div_tendsto_zero (cutoff : ℕ → ℕ) (c η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2)) :
  Filter.Tendsto.{0, 0}
    (fun n => HDiv.hDiv.{0, 0, 0} (CVQKD.Batched.deltaFin n (cutoff n) η (HMul.hMul.{0, 0, 0} c (Real.log ↑n))) ↑n)
    Filter.atTop.{0} (nhds.{0} 0)
```

## CVQKD.V035.eve_nontrivial_of_attack

```lean
CVQKD.V035.eve_nontrivial_of_attack.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E] [InnerProductSpace.{0, u_1} ℂ E]
  [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] (n : ℕ)
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_1} n E) :
  Nontrivial.{u_1} E
```

## CVQKD.V035.finite_key_security

```lean
CVQKD.V035.finite_key_security.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.V035.Protocol.{u_1} n m r q V) {E : Type u_2} [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E]
  [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K]
  [Fintype.{u_4} F] [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K]
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_2} n E)
  (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) (εPA : ℝ) (hε : LT.lt.{0} 0 εPA)
  (hlen :
    LE.le.{0} (↑ell)
      (HSub.hSub.{0, 0, 0}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar)) ↑m)
            ↑r)
          (CVQKD.Batched.deltaFin n cutoff η t))
        (HMul.hMul.{0, 0, 0} 2 (Real.logb 2 (HDiv.hDiv.{0, 0, 0} 1 εPA))))) :
  LE.le.{0}
      (HMul.hMul.{0, 0, 0} (1 / 2)
        (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
          (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
            (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash)
            (CVQKD.Batched.nativeIdealFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash))))
      (HAdd.hAdd.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) t u)
          (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
        (HDiv.hDiv.{0, 0, 0} εPA 2)) ∧
    LE.le.{0}
      (CVQKD.Batched.outputMismatchMass.{u_1, u_2, u_3, u_4}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
          (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash))
      (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))
```

## CVQKD.V035.finite_key_security_grid

```lean
CVQKD.V035.finite_key_security_grid.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V]
  (P : CVQKD.V035.Protocol.{u_1} n m r q V) {E : Type u_2} [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E]
  [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] {K : Type u_3} {F : Type u_4} [Fintype.{u_3} K]
  [Fintype.{u_4} F] [DecidableEq.{u_3 + 1} K] [Nonempty.{u_3 + 1} K]
  (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter) (attack : CVQKD.Channels.BlockChannel.{u_2} n E)
  (cutoff : ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1)
  (herr : LT.lt.{0} (CVQKD.Operator.errorBound n cutoff η) 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (grid : ℝ) (hgrid : LT.lt.{0} 0 grid)
  (hscore :
    Eq.{1} (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
      ((CVQKD.HolevoScore.explicitGradient reference).gridRound grid).normalized)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.gridCeil grid (CVQKD.HolevoScore.explicitIntercept reference))
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} ((CVQKD.HolevoScore.explicitGradient reference).gridRound grid).mB
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_4} p)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{0, u_3, u_4} p hash) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_3} K) (HPow.hPow.{0, 0, 0} 2 ell)) (εPA : ℝ) (hε : LT.lt.{0} 0 εPA)
  (hlen :
    LE.le.{0} (↑ell)
      (HSub.hSub.{0, 0, 0}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar)) ↑m)
            ↑r)
          (CVQKD.Batched.deltaFin n cutoff η t))
        (HMul.hMul.{0, 0, 0} 2 (Real.logb 2 (HDiv.hDiv.{0, 0, 0} 1 εPA))))) :
  LE.le.{0}
      (HMul.hMul.{0, 0, 0} (1 / 2)
        (Norm.norm.{max (max (max u_1 u_2) u_3) u_4}
          (HSub.hSub.{max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4, max (max (max u_1 u_2) u_3) u_4}
            (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash)
            (CVQKD.Batched.nativeIdealFlaggedState.{u_2, u_1, u_3, u_4}
              (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p
              hash))))
      (HAdd.hAdd.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Batched.epsilonRed n cutoff η (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) t u)
          (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r)))
        (HDiv.hDiv.{0, 0, 0} εPA 2)) ∧
    LE.le.{0}
      (CVQKD.Batched.outputMismatchMass.{u_1, u_2, u_3, u_4}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.Batched.nativeActualFlaggedState.{u_2, u_1, u_3, u_4}
          (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) sourceParameter attack p hash))
      (HPow.hPow.{0, 0, 0} 2 (Neg.neg.{0} ↑r))
```

## CVQKD.V035.framePolynomialConstant

```lean
CVQKD.V035.framePolynomialConstant (η : ℝ) : ℝ
```

## CVQKD.V035.framePolynomialConstant._proof_1

```lean
CVQKD.V035.framePolynomialConstant._proof_1 : (HAdd.hAdd.{0, 0, 0} 5 1).AtLeastTwo
```

## CVQKD.V035.framePolynomialConstant_nonneg

```lean
CVQKD.V035.framePolynomialConstant_nonneg (η : ℝ) : LE.le.{0} 0 (CVQKD.V035.framePolynomialConstant η)
```

## CVQKD.V035.gaussianReference_total_operator

```lean
CVQKD.V035.gaussianReference_total_operator.{u_1, u_2} {L : Type u_1} {E : Type u_2} [MeasurableSpace.{u_1} L]
  {μ : MeasureTheory.Measure.{u_1} L} [MeasureTheory.IsProbabilityMeasure.{u_1} μ] [NormedAddCommGroup.{u_2} E]
  [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] (n : ℕ) {s : L → ℝ}
  (hs : Measurable.{u_1, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_2} E}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_1, u_2} σ μ)
  (hσ0 : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_2} (σ l))
  (hσ1 : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l)) 1) :
  Eq.{u_2 + 1}
    (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_2}
      (CVQKD.Parallel.Reconciliation.gaussianEveReference.{u_1, u_2} n s σ μ) MeasureTheory.MeasureSpace.volume.{0})
    (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_1, u_2} σ μ)
```

## CVQKD.V035.gaussianReference_total_trace

```lean
CVQKD.V035.gaussianReference_total_trace.{u_1, u_2} {L : Type u_1} {E : Type u_2} [MeasurableSpace.{u_1} L]
  {μ : MeasureTheory.Measure.{u_1} L} [MeasureTheory.IsProbabilityMeasure.{u_1} μ] [NormedAddCommGroup.{u_2} E]
  [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] (n : ℕ) {s : L → ℝ}
  (hs : Measurable.{u_1, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_2} E}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_1, u_2} σ μ)
  (hσ0 : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_2} (σ l))
  (hσ1 : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l)) 1) :
  Eq.{1}
    (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_2}
        (CVQKD.Parallel.Reconciliation.gaussianEveReference.{u_1, u_2} n s σ μ y))
    (∫ (l : L), CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l) ∂μ)
```

## CVQKD.V035.gaussianReference_total_trace_le_one

```lean
CVQKD.V035.gaussianReference_total_trace_le_one.{u_1, u_2} {L : Type u_1} {E : Type u_2} [MeasurableSpace.{u_1} L]
  {μ : MeasureTheory.Measure.{u_1} L} [MeasureTheory.IsProbabilityMeasure.{u_1} μ] [NormedAddCommGroup.{u_2} E]
  [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E] [TopologicalSpace.SeparableSpace.{u_2} E] (n : ℕ) {s : L → ℝ}
  (hs : Measurable.{u_1, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_2} E}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_1, u_2} σ μ)
  (hσ0 : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_2} (σ l))
  (hσ1 : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} (σ l)) 1) :
  LE.le.{0}
    (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_2}
        (CVQKD.Parallel.Reconciliation.gaussianEveReference.{u_1, u_2} n s σ μ y))
    1
```

## CVQKD.V035.goodPrehashBlocks

```lean
CVQKD.V035.goodPrehashBlocks.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup.{u_1} E] [InnerProductSpace.{0, u_1} ℂ E]
  {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_2} [Fintype.{u_2} V]
  [MeasurableSpace.{u_2} V] [MeasurableSingletonClass.{u_2} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_2} n m r q V)
  (Ω : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} E) :
  Prod.{0, u_2} (CVQKD.Parallel.Reconciliation.RawTargets n) (CVQKD.Batched.Batch.{u_2} P) →
    CVQKD.TraceClass.HermitianTC.{u_1} E
```

## CVQKD.V035.goodPrehashBlocks._proof_1

```lean
CVQKD.V035.goodPrehashBlocks._proof_1 : NeZero.{0} (HAdd.hAdd.{0, 0, 0} 1 1)
```

## CVQKD.V035.jointRecordResource_to_optical

```lean
CVQKD.V035.jointRecordResource_to_optical.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n : ℕ} {η C d : ℝ}
  {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  {Ω : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} E}
  (h : CVQKD.V035.JointRecordResource.{u_1} n η C d A Ω) :
  ∃ W σ,
    CVQKD.V035Parallel.Optical.FullRecordProperties.{u_1, 0} n (CVQKD.Operator.normalizedMeasure n η)
      CVQKD.Components.bobVariance σ (Set.indicator.{0, u_1} A Ω) W d C
```

## CVQKD.V035.log_deFinettiCoefficient_div_tendsto_zero

```lean
CVQKD.V035.log_deFinettiCoefficient_div_tendsto_zero (cutoff : ℕ → ℕ) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1)
  (herr : ∀ᶠ (n : ℕ) in Filter.atTop.{0}, LE.le.{0} (CVQKD.Operator.errorBound n (cutoff n) η) (1 / 2)) :
  Filter.Tendsto.{0, 0}
    (fun n => HDiv.hDiv.{0, 0, 0} (Real.logb 2 (CVQKD.VirtualSymmetry.deFinettiCoefficient n (cutoff n) η)) ↑n)
    Filter.atTop.{0} (nhds.{0} 0)
```

## CVQKD.V035.log_deFinettiCoefficient_div_tendsto_zero._proof_1_1

```lean
CVQKD.V035.log_deFinettiCoefficient_div_tendsto_zero._proof_1_1 (n : ℕ) (hn : LE.le.{0} 4 n) : ¬LT.lt.{0} 0 n → False
```

## CVQKD.V035.logarithmic_parameter_div_tendsto_zero

```lean
CVQKD.V035.logarithmic_parameter_div_tendsto_zero (c : ℝ) :
  Filter.Tendsto.{0, 0} (fun n => HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} c (Real.log ↑n)) ↑n) Filter.atTop.{0}
    (nhds.{0} 0)
```

## CVQKD.V035.logarithmic_parameter_eventually_admissible

```lean
CVQKD.V035.logarithmic_parameter_eventually_admissible (c : ℝ) (hc : LT.lt.{0} 0 c) :
  ∀ᶠ (n : ℕ) in Filter.atTop.{0},
    LT.lt.{0} 0 (HMul.hMul.{0, 0, 0} c (Real.log ↑n)) ∧
      LT.lt.{0} (HMul.hMul.{0, 0, 0} c (Real.log ↑n)) (HDiv.hDiv.{0, 0, 0} (↑n) 2)
```

## CVQKD.V035.logarithmic_parameter_eventually_admissible._proof_1_1

```lean
CVQKD.V035.logarithmic_parameter_eventually_admissible._proof_1_1 (n : ℕ) (hn : LE.le.{0} 2 n) : ¬LT.lt.{0} 1 n → False
```

## CVQKD.V035.normalizedAmplitudeCertificates

```lean
CVQKD.V035.normalizedAmplitudeCertificates.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  CVQKD.Amplitude.AmplitudeCertificates n η
    (CVQKD.HolevoScore.KernelProtocol.test.{u_1}
        (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))).event
    (CVQKD.HolevoScore.componentError t u) (CVQKD.SecondSimplification.exponent n chiBar t)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_1

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_1 : (HAdd.hAdd.{0, 0, 0} 1 1).AtLeastTwo
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_10

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_10 :
  MeasureTheory.OuterMeasureClass.{0, 0} (MeasureTheory.Measure.{0} CVQKD.Fock.ParameterMatrix)
    CVQKD.Fock.ParameterMatrix
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_11

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_11.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    CVQKD.TraceClass.HermitianTC.Positive.{0}
      ((CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
            (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
              hcap)).reference
        Λ)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_12

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_12.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    Eq.{1}
      (CVQKD.TraceClass.HermitianTC.realTrace.{0}
        ((CVQKD.HolevoScore.actualCertificates
              (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
              (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
              (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
              (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
              (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
              (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
              (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
              (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
                hcap)).reference
          Λ))
      1
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_13

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_13.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  Measurable.{0, 0}
    (CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
        (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
          hcap)).width
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_14

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_14.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    LT.lt.{0} 0
      ((CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
            (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
              hcap)).width
        Λ)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_15

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_15.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη1 : LT.lt.{0} η 1) (t u : ℝ)
  (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        HPow.hPow.{0, 0, 0}
          (Norm.norm.{0}
            (HSub.hSub.{0, 0, 0}
              (CVQKD.Amplitude.componentAmplitude n
                ((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).acceptance n
                  (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
                Λ z)
              (CVQKD.HolevoScore.selectedAmplitude
                (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) n t u
                (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) Λ z)))
          2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
      (CVQKD.HolevoScore.componentError t u)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_16

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_16 {n : ℕ} :
  ContinuousAdd.{0} ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_17

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_17 {n : ℕ} :
  SMulCommClass.{0, 0, 0} ℂ ℝ ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_18

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_18 {n : ℕ} :
  ContinuousConstSMul.{0, 0} ℝ ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_19

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_19 {n : ℕ} : Module.Finite.{0, 0} ℝ (WithLp.{0} 2 (Fin n → ℂ))
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_2

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) :
  (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).psd
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_20

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_20 {n : ℕ} : BorelSpace.{0} (PiLp.{0, 0} 2 fun x => ℂ)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_21

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_21 {n : ℕ}
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) : IsBoundedSMul.{0, 0} ℝ ℂ
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_22

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_22 {n : ℕ}
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) : IsBoundedSMul.{0, 0} ℂ ℂ
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_23

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_23 {n : ℕ} : SMulCommClass.{0, 0, 0} ℂ ℝ ↥(lp.{0, 0} (fun x => ℂ) 2)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_24

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_24 {n : ℕ} :
  ContinuousConstSMul.{0, 0} ℝ ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_25

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_25 {n : ℕ} :
  MeasureTheory.OuterMeasureClass.{0, 0} (MeasureTheory.Measure.{0} (CVQKD.VirtualSymmetry.Outcome n))
    (CVQKD.VirtualSymmetry.Outcome n)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_26

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_26.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{0}
        (CVQKD.TraceClass.HermitianTC.operator.{0}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, 0}
            (fun x =>
              CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0}
                ((CVQKD.HolevoScore.actualCertificates
                      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                      (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
                      (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
                      (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
                      (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                      (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                      (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                      (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc
                        hround hcap)).witness
                  Λ (Prod.mk.{0, 0} x y)))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t))
            (CVQKD.VirtualSymmetry.gaussianDensity n
              ((CVQKD.HolevoScore.actualCertificates
                    (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                    (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
                    (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
                    (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
                    (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                    (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                    (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                    (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc
                      hround hcap)).width
                Λ)
              y))
          (CVQKD.TraceClass.HermitianTC.operator.{0}
            ((CVQKD.HolevoScore.actualCertificates
                  (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
                  (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
                  (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
                  (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
                  (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
                    hcap)).reference
              Λ)))
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_3

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) :
  LT.lt.{0} 0
    (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).mA
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).mB)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_4

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) : LE.le.{0} 4 n
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_5

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_5.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) : Dvd.dvd.{0} 4 n
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_6

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_6.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  MeasureTheory.MemLp.{0, 0}
    (fun p =>
      (CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
            (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
              hcap)).witness
        p.1 p.2)
    2 (MeasureTheory.Measure.prod.{0, 0} (CVQKD.Operator.normalizedMeasure n η) (CVQKD.VirtualSymmetry.recordMeasure n))
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_7

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_7.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (Λ : CVQKD.Fock.ParameterMatrix) (z : CVQKD.VirtualSymmetry.Records n) :
  z ∉
      (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).acceptance n
        (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) →
    Eq.{1}
      ((CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
            (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
            (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
            (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
              hcap)).witness
        Λ z)
      0
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_8

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_8 {n : ℕ} : CompleteSpace.{0} ↥(lp.{0, 0} (fun x => ℂ) 2)
```

## CVQKD.V035.normalizedAmplitudeCertificates._proof_9

```lean
CVQKD.V035.normalizedAmplitudeCertificates._proof_9.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  MeasureTheory.AEStronglyMeasurable.{0, 0}
    (CVQKD.HolevoScore.actualCertificates (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_2.{u_1} P)
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_3.{u_1} P) n
        (CVQKD.V035.normalizedAmplitudeCertificates._proof_4.{u_1} P) η hη0 hη1 t u chiBar ht hu hun
        (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
        (CVQKD.V035.normalized_component_holevo_cap.{u_1} P u chiBar reference href kappaH c hkappaH hc hround
          hcap)).reference
    (CVQKD.Operator.normalizedMeasure n η)
```

## CVQKD.V035.normalizedAmplitudeCertificates_error_pointwise

```lean
CVQKD.V035.normalizedAmplitudeCertificates_error_pointwise.{u_1} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η) (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ)
  (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      HPow.hPow.{0, 0, 0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0}
            (CVQKD.Amplitude.componentAmplitude n
              (CVQKD.HolevoScore.KernelProtocol.test.{u_1}
                  (CVQKD.HolevoScore.Protocol.toKernel.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))).event
              Λ z)
            ((CVQKD.V035.normalizedAmplitudeCertificates.{u_1} P η hη0 hη1 t u chiBar ht hu hun reference href kappaH c
                  hkappaH hc hround hcap).witness
              Λ z)))
        2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (Max.max.{0} (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} t))) (Real.exp (Neg.neg.{0} u)))
```

## CVQKD.V035.normalizedAmplitudeCertificates_reference

```lean
CVQKD.V035.normalizedAmplitudeCertificates_reference.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  Eq.{1}
    (CVQKD.V035.normalizedAmplitudeCertificates.{u_1} P η hη0 hη1 t u chiBar ht hu hun reference href kappaH c hkappaH
        hc hround hcap).reference
    (CVQKD.Components.eveMarginal n)
```

## CVQKD.V035.normalizedAmplitudeCertificates_width

```lean
CVQKD.V035.normalizedAmplitudeCertificates_width.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  Eq.{1}
    (CVQKD.V035.normalizedAmplitudeCertificates.{u_1} P η hη0 hη1 t u chiBar ht hu hun reference href kappaH c hkappaH
        hc hround hcap).width
    CVQKD.Components.bobVariance
```

## CVQKD.V035.normalizedAmplitudeCertificates_witness

```lean
CVQKD.V035.normalizedAmplitudeCertificates_witness.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (η : ℝ) (hη0 : LT.lt.{0} 0 η)
  (hη1 : LT.lt.{0} η 1) (t u chiBar : ℝ) (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar) :
  Eq.{1}
    (CVQKD.V035.normalizedAmplitudeCertificates.{u_1} P η hη0 hη1 t u chiBar ht hu hun reference href kappaH c hkappaH
        hc hround hcap).witness
    (CVQKD.HolevoScore.selectedAmplitude (CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)) n t
      u (CVQKD.HolevoScore.Protocol.A.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
      (CVQKD.HolevoScore.Protocol.B.{u_1} (CVQKD.V035.Protocol.data.{u_1} P))
      (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
```

## CVQKD.V035.normalizedGridThreshold_grid

```lean
CVQKD.V035.normalizedGridThreshold_grid (h k μ factor margin : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.normalizedGridThreshold h k μ factor margin)
    (CVQKD.HolevoScore.gridCeil (HDiv.hDiv.{0, 0, 0} h k) (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} μ factor) margin))
```

## CVQKD.V035.normalized_component_holevo_cap

```lean
CVQKD.V035.normalized_component_holevo_cap.{u_1} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.V035.Protocol.{u_1} n m r q V) (u chiBar : ℝ) (reference : Fin 4 → ℝ)
  (href : CVQKD.HolevoScore.StrictPhysical reference) (kappaH c : ℝ) (hkappaH : LT.lt.{0} 0 kappaH)
  (hc : LE.le.{0} (CVQKD.HolevoScore.explicitIntercept reference) c)
  (hround :
    (((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).scale kappaH).difference
        (CVQKD.HolevoScore.explicitGradient reference)).psd)
  (hcap :
    LE.le.{0}
      (HAdd.hAdd.{0, 0, 0} c
        (HDiv.hDiv.{0, 0, 0}
          (HMul.hMul.{0, 0, 0} kappaH (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
          (CVQKD.Parallel.Probability.kappaMinus n u)))
      chiBar)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (_hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (hg :
    Membership.mem.{0, 0}
      ((CVQKD.HolevoScore.Protocol.score.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)).region n u
        (CVQKD.HolevoScore.Protocol.tau.{u_1} (CVQKD.V035.Protocol.data.{u_1} P)))
      (CVQKD.Parallel.Probability.componentParameters Λ)) :
  LE.le.{0} (CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ) chiBar
```

## CVQKD.V035.normalized_execute_eq

```lean
CVQKD.V035.normalized_execute_eq.{u_1, u_2, u_3} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) {F : Type u_2} {K : Type u_3}
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) (z : CVQKD.Parallel.Reconciliation.RawTargets n) (v : V)
  (f : F) (xy : CVQKD.VirtualSymmetry.Records n) :
  Eq.{max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)}
    (CVQKD.Batched.execute.{u_1, u_2, u_3}
      (CVQKD.HolevoScore.Protocol.toKernel.{u_1}
        (CVQKD.V035.Protocol.data.{u_1} (CVQKD.V035.Protocol.ofWeighted.{u_1} P hB)))
      hash z v f xy)
    (CVQKD.Batched.execute.{u_1, u_2, u_3} (CVQKD.HolevoScore.Protocol.toKernel.{u_1} P) hash z v f xy)
```

## CVQKD.V035.normalized_native_actual_eq

```lean
CVQKD.V035.normalized_native_actual_eq.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) {F : Type u_2} {K : Type u_3}
  [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V] [Fintype.{u_2} F] [Fintype.{u_3} K]
  [DecidableEq.{u_3 + 1} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_4} n E) (p : F → ℝ)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  Eq.{max (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)) (u_4 + 1)}
    (CVQKD.Batched.nativeActualFlaggedState.{u_4, u_1, u_3, u_2}
      (CVQKD.HolevoScore.Protocol.toKernel.{u_1}
        (CVQKD.V035.Protocol.data.{u_1} (CVQKD.V035.Protocol.ofWeighted.{u_1} P hB)))
      sourceParameter attack p hash)
    (CVQKD.Batched.nativeActualFlaggedState.{u_4, u_1, u_3, u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_1} P)
      sourceParameter attack p hash)
```

## CVQKD.V035.normalized_native_ideal_eq

```lean
CVQKD.V035.normalized_native_ideal_eq.{u_1, u_2, u_3, u_4} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_1} [Fintype.{u_1} V] (P : CVQKD.HolevoScore.Protocol.{u_1} n m r q V)
  (hB : LT.lt.{0} 0 (CVQKD.HolevoScore.Protocol.score.{u_1} P).mB) {F : Type u_2} {K : Type u_3}
  [MeasurableSpace.{u_1} V] [MeasurableSingletonClass.{u_1} V] [Fintype.{u_2} F] [Fintype.{u_3} K]
  [DecidableEq.{u_3 + 1} K] {E : Type u_4} [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (sourceParameter : CVQKD.Parallel.SourceReplacement.Parameter)
  (attack : CVQKD.Channels.BlockChannel.{u_4} n E) (p : F → ℝ)
  (hash : F → CVQKD.Parallel.Reconciliation.RawTargets n → K) :
  Eq.{max (max (max (u_1 + 1) (u_2 + 1)) (u_3 + 1)) (u_4 + 1)}
    (CVQKD.Batched.nativeIdealFlaggedState.{u_4, u_1, u_3, u_2}
      (CVQKD.HolevoScore.Protocol.toKernel.{u_1}
        (CVQKD.V035.Protocol.data.{u_1} (CVQKD.V035.Protocol.ofWeighted.{u_1} P hB)))
      sourceParameter attack p hash)
    (CVQKD.Batched.nativeIdealFlaggedState.{u_4, u_1, u_3, u_2} (CVQKD.HolevoScore.Protocol.toKernel.{u_1} P)
      sourceParameter attack p hash)
```

## CVQKD.V035.normalized_rounded_upper_test_iff

```lean
CVQKD.V035.normalized_rounded_upper_test_iff (M : CVQKD.HolevoScore.Score) (hB : LT.lt.{0} 0 M.mB) (h : ℝ)
  (g : Fin 4 → ℝ) (q : CVQKD.Parallel.Reconciliation.Quantization) (A B factor a b r i ε : ℝ) :
  LE.le.{0} (M.normalized.upper a b r i ε)
      (CVQKD.HolevoScore.normalizedGridThreshold h M.mB (M.normalized.value g) factor
        (M.normalized.reconstructionAllowance q A B)) ↔
    LE.le.{0} (M.upper a b r i ε)
      (CVQKD.HolevoScore.gridCeil h
        (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (M.value g) factor) (M.reconstructionAllowance q A B)))
```

## CVQKD.V035.normalizingMass_polynomial_bound

```lean
CVQKD.V035.normalizingMass_polynomial_bound (n : ℕ) (hn : LE.le.{0} 4 n) (η : ℝ) :
  LE.le.{0} (CVQKD.Operator.normalizingMass n η)
    (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (CVQKD.V035.framePolynomialConstant η) (HPow.hPow.{0, 0, 0} (↑n) 4)) 2)
```

## CVQKD.V035.optical_measuredAmplitude_eq

```lean
CVQKD.V035.optical_measuredAmplitude_eq (n : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (psi : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredAmplitude n A psi)
    (CVQKD.Amplitude.acceptedAmplitude.{0} n A ((CVQKD.Purification.physicalEveEquiv n) psi))
```

## CVQKD.V035.optical_projectedCompression_eq

```lean
CVQKD.V035.optical_projectedCompression_eq (n K : ℕ) :
  Eq.{1}
    (CVQKD.V035Parallel.Optical.projectedCompression.{0, 0}
      (CVQKD.Purification.cutoffInclude.{0} (CVQKD.Purification.ABModes n) K))
    (CVQKD.SecondSimplification.copyProjectionCLM n K)
```

## CVQKD.V035.optical_to_jointRecordResource

```lean
CVQKD.V035.optical_to_jointRecordResource.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n : ℕ} {η C d : ℝ}
  [MeasureTheory.IsProbabilityMeasure.{0} (CVQKD.Operator.normalizedMeasure n η)] (hη1 : LT.lt.{0} η 1)
  {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} E}
  {σ : CVQKD.Fock.ParameterMatrix → CVQKD.TraceClass.HermitianTC.{u_1} E}
  (h :
    CVQKD.V035Parallel.Optical.FullRecordProperties.{u_1, 0} n (CVQKD.Operator.normalizedMeasure n η)
      CVQKD.Components.bobVariance σ (Set.indicator.{0, u_1} A Ω) W d C) :
  CVQKD.V035.JointRecordResource.{u_1} n η C d A Ω
```

## CVQKD.V035.prehashCoefficient_eq_entropy

```lean
CVQKD.V035.prehashCoefficient_eq_entropy.{u_2} {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization}
  {V : Type u_2} [Fintype.{u_2} V] (P : CVQKD.HolevoScore.KernelProtocol.{u_2} n m r q V) (cutoff : ℕ) (η t chiBar : ℝ)
  (hc : LT.lt.{0} 0 (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)) :
  Eq.{1}
    (CVQKD.HolevoScore.KernelProtocol.prehashCoefficient.{u_2} P
      (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
        (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t))))
    (HPow.hPow.{0, 0, 0} 2
      (Neg.neg.{0}
        (HSub.hSub.{0, 0, 0}
          (HSub.hSub.{0, 0, 0}
            (HSub.hSub.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} 2 ↑n) (HMul.hMul.{0, 0, 0} (↑n) chiBar))
              (CVQKD.Batched.deltaFin n cutoff η t))
            ↑m)
          ↑r)))
```

## CVQKD.V035.residual_acceptance_eq

```lean
CVQKD.V035.residual_acceptance_eq (n : ℕ) (a : ℂ) (δ A B tau : ℝ) :
  Eq.{1} ((CVQKD.HolevoScore.residualScore a δ).acceptance n A B tau)
    (Set.ofPred.{0} fun z =>
      LE.le.{0} (HDiv.hDiv.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z.1) 2) ↑n) A ∧
        LE.le.{0} (HDiv.hDiv.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z.2) 2) ↑n) B ∧
          LE.le.{0} (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2) tau)
```

## CVQKD.V035.residual_actual_false_acceptance

```lean
CVQKD.V035.residual_actual_false_acceptance (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (u A B tau : ℝ)
  (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (hout : CVQKD.Parallel.Probability.componentParameters Λ ∉ (CVQKD.HolevoScore.residualScore a δ).region n u tau) :
  LE.le.{0}
    (MeasureTheory.Measure.real.{0} (CVQKD.Parallel.Probability.actualRecordLaw n Λ)
      (Set.ofPred.{0} fun z =>
        LE.le.{0} (HDiv.hDiv.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z.1) 2) ↑n) A ∧
          LE.le.{0} (HDiv.hDiv.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z.2) 2) ↑n) B ∧
            LE.le.{0} (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2) tau))
    (Real.exp (Neg.neg.{0} u))
```

## CVQKD.V035.residual_actual_mgf

```lean
CVQKD.V035.residual_actual_mgf (a : ℂ) {δ : ℝ} (hδ : LE.le.{0} 0 δ) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) (θ : ℝ)
  (hθ : LT.lt.{0} θ 1) :
  MeasureTheory.Integrable.{0, 0}
      (fun z =>
        Real.exp
          (HMul.hMul.{0, 0, 0} θ
            (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑n) (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2))
              (CVQKD.HolevoScore.residualMean a δ (CVQKD.Parallel.Probability.componentParameters Λ)))))
      (CVQKD.Parallel.Probability.actualRecordLaw n Λ) ∧
    LE.le.{0}
      (ProbabilityTheory.mgf.{0}
        (fun z =>
          HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑n) (CVQKD.HolevoScore.residualStatistic n a δ z.1 z.2))
            (CVQKD.HolevoScore.residualMean a δ (CVQKD.Parallel.Probability.componentParameters Λ)))
        (CVQKD.Parallel.Probability.actualRecordLaw n Λ) θ)
      (HPow.hPow.{0, 0, 0} (Inv.inv.{0} (HSub.hSub.{0, 0, 0} 1 θ)) n)
```

## CVQKD.V035.resourceCoefficient_eq

```lean
CVQKD.V035.resourceCoefficient_eq (n cutoff : ℕ) (η t chiBar : ℝ)
  (hc : LT.lt.{0} 0 (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)) :
  Eq.{1}
    (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η)
      (HPow.hPow.{0, 0, 0} 2 (CVQKD.SecondSimplification.exponent n chiBar t)))
    (HPow.hPow.{0, 0, 0} 2
      (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑n) chiBar) (CVQKD.Batched.deltaFin n cutoff η t)))
```

## CVQKD.V035.rounded_holevo_cap_eq_weighted

```lean
CVQKD.V035.rounded_holevo_cap_eq_weighted (h c tauWeighted κ : ℝ) {k : ℝ} (hk : LT.lt.{0} 0 k) :
  Eq.{1}
    (CVQKD.HolevoScore.gridCeil h
      (HAdd.hAdd.{0, 0, 0} c (HDiv.hDiv.{0, 0, 0} (HMul.hMul.{0, 0, 0} k (HDiv.hDiv.{0, 0, 0} tauWeighted k)) κ)))
    (CVQKD.HolevoScore.gridCeil h (HAdd.hAdd.{0, 0, 0} c (HDiv.hDiv.{0, 0, 0} tauWeighted κ)))
```

## CVQKD.V035.sqrt_thermal_div

```lean
CVQKD.V035.sqrt_thermal_div (n : ℕ) (hn : LT.lt.{0} 0 n) (t : ℝ) :
  Eq.{1} (HDiv.hDiv.{0, 0, 0} √(HMul.hMul.{0, 0, 0} (↑n) t) ↑n) √(HDiv.hDiv.{0, 0, 0} t ↑n)
```

## CVQKD.V035.sqrt_thermal_div._simp_1_1

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2] [NeZero.{u_2} 2] :
  Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_2

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3] [NeZero.{u_2} 3] :
  Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_3

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4] [NeZero.{u_2} 4] :
  Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_4

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀] [NoZeroDivisors.{u_1} M₀]
  {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_5

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀} [IsReduced.{u_1} M₀]
  (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_6

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀} (n : ℤ) :
  Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.V035.sqrt_thermal_div._simp_1_7

```lean
CVQKD.V035.sqrt_thermal_div._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R] [CharZero.{u_1} R] (n : ℕ) :
  Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.V035.subnormalResource_to_optical

```lean
CVQKD.V035.subnormalResource_to_optical.{u_1} {E : Type u_1} [NormedAddCommGroup.{u_1} E]
  [InnerProductSpace.{0, u_1} ℂ E] [CompleteSpace.{u_1} E] [TopologicalSpace.SeparableSpace.{u_1} E] {n cutoff : ℕ}
  {η b d : ℝ} [MeasureTheory.IsProbabilityMeasure.{0} (CVQKD.Operator.normalizedMeasure n η)] (hη1 : LT.lt.{0} η 1)
  {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  {ρ :
    CVQKD.TraceClass.HermitianTC.{u_1}
      ↥(CVQKD.Purification.EveSpace.{0, u_1} (CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) E)}
  (h : CVQKD.SecondSimplification.SubnormalResourceConclusion.{u_1} n cutoff η b d A CVQKD.Components.bobVariance ρ) :
  ∃ W σ,
    CVQKD.V035Parallel.Optical.FullRecordProperties.{u_1, 0} n (CVQKD.Operator.normalizedMeasure n η)
      CVQKD.Components.bobVariance σ (CVQKD.Heterodyne.acceptedDensity.{u_1} n A ρ) W d
      (HMul.hMul.{0, 0, 0} (CVQKD.VirtualSymmetry.deFinettiCoefficient n cutoff η) (HPow.hPow.{0, 0, 0} 2 b))
```

## CVQKD.V035Parallel.Classical.correlatedIdeal_blockNorm_le

```lean
CVQKD.V035Parallel.Classical.correlatedIdeal_blockNorm_le.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (ρ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  LE.le.{0} (CVQKD.Parallel.Extraction.blockNorm.{u_2, u_4} (CVQKD.Security.correlatedIdeal.{u_2, u_4} ρ))
    (CVQKD.Parallel.Extraction.blockNorm.{u_2, u_4} ρ)
```

## CVQKD.V035Parallel.Classical.correlatedIdeal_sub

```lean
CVQKD.V035Parallel.Classical.correlatedIdeal_sub.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (ρ σ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{max (u_2 + 1) (u_4 + 1)}
    (CVQKD.Security.correlatedIdeal.{u_2, u_4} fun ab => HSub.hSub.{u_4, u_4, u_4} (ρ ab) (σ ab)) fun ab =>
    HSub.hSub.{u_4, u_4, u_4} (CVQKD.Security.correlatedIdeal.{u_2, u_4} ρ ab)
      (CVQKD.Security.correlatedIdeal.{u_2, u_4} σ ab)
```

## CVQKD.V035Parallel.Classical.jointDefect

```lean
CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  (ρ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) : ℝ
```

## CVQKD.V035Parallel.Classical.jointDefect._proof_1

```lean
CVQKD.V035Parallel.Classical.jointDefect._proof_1 : (HAdd.hAdd.{0, 0, 0} 1 1).AtLeastTwo
```

## CVQKD.V035Parallel.Classical.jointDefect.congr_simp

```lean
CVQKD.V035Parallel.Classical.jointDefect.congr_simp.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  {inst✝ : DecidableEq.{u_2 + 1} K} [DecidableEq.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E]
  [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  (ρ ρ✝ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) (e_ρ : Eq.{max (u_2 + 1) (u_4 + 1)} ρ ρ✝) :
  Eq.{1} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} ρ)
    (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} ρ✝)
```

## CVQKD.V035Parallel.Classical.jointDefect.eq_1

```lean
CVQKD.V035Parallel.Classical.jointDefect.eq_1.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E]
  (ρ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{1} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} ρ)
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (CVQKD.Parallel.Extraction.blockNorm.{u_2, u_4} fun ab =>
        HSub.hSub.{u_4, u_4, u_4} (ρ ab) (CVQKD.Security.correlatedIdeal.{u_2, u_4} ρ ab)))
```

## CVQKD.V035Parallel.Classical.jointDefect_approximation

```lean
CVQKD.V035Parallel.Classical.jointDefect_approximation.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (ρ σ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  LE.le.{0} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} ρ)
    (HAdd.hAdd.{0, 0, 0} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} σ)
      (CVQKD.Parallel.Extraction.blockNorm.{u_2, u_4} fun ab => HSub.hSub.{u_4, u_4, u_4} (ρ ab) (σ ab)))
```

## CVQKD.V035Parallel.Classical.jointDefect_copyKey

```lean
CVQKD.V035Parallel.Classical.jointDefect_copyKey.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (ω : K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{1} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} (CVQKD.Security.copyKey.{u_2, u_4} ω))
    (CVQKD.Parallel.Extraction.keyDefect.{u_2, u_4} ω)
```

## CVQKD.V035Parallel.Classical.jointDefect_eq_distance

```lean
CVQKD.V035Parallel.Classical.jointDefect_eq_distance.{u_2, u_4} {K : Type u_2} {E : Type u_4} [Fintype.{u_2} K]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (ρ : Prod.{u_2, u_2} K K → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{1} (CVQKD.V035Parallel.Classical.jointDefect.{u_2, u_4} ρ)
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (Norm.norm.{max u_2 u_4}
        (HSub.hSub.{max u_2 u_4, max u_2 u_4, max u_2 u_4} (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_2, u_4} ρ)
          (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_2, u_4} (CVQKD.Security.correlatedIdeal.{u_2, u_4} ρ)))))
```

## CVQKD.V035Parallel.Classical.jointDefect_eq_distance._simp_1_2

```lean
CVQKD.V035Parallel.Classical.jointDefect_eq_distance._simp_1_2.{u_1, u_2} {J : Type u_1} {E : Type u_2}
  [Fintype.{u_1} J] [NormedAddCommGroup.{u_2} E] [InnerProductSpace.{0, u_2} ℂ E] [CompleteSpace.{u_2} E]
  (T S : J → CVQKD.TraceClass.HermitianTC.{u_2} E) :
  Eq.{(max u_2 u_1) + 1}
    (HSub.hSub.{max u_1 u_2, max u_1 u_2, max u_1 u_2} (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} T)
      (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} S))
    (CVQKD.TraceClass.HermitianTC.diagonalAssembly.{u_1, u_2} fun j => HSub.hSub.{u_2, u_2, u_2} (T j) (S j))
```

## CVQKD.V035Parallel.Classical.joint_extraction

```lean
CVQKD.V035Parallel.Classical.joint_extraction.{u_1, u_2, u_3, u_4} {Z : Type u_1} {K : Type u_2} {F : Type u_3}
  {E : Type u_4} [Fintype.{u_1} Z] [Fintype.{u_2} K] [Fintype.{u_3} F] [DecidableEq.{u_1 + 1} Z]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_3} p) (h : F → Z → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{u_1, u_2, u_3} p h) (ell : ℕ)
  (hcard : Eq.{1} (Fintype.card.{u_2} K) (HPow.hPow.{0, 0, 0} 2 ell))
  (ρ : Prod.{u_1, u_1} Z Z → CVQKD.TraceClass.HermitianTC.{u_4} E) (good W : Z → CVQKD.TraceClass.HermitianTC.{u_4} E)
  (σ : CVQKD.TraceClass.HermitianTC.{u_4} E) (a d εbad : ℝ)
  (hW : ∀ (z : Z), CVQKD.TraceClass.HermitianTC.Positive.{u_4} (W z))
  (hσ : CVQKD.TraceClass.HermitianTC.Positive.{u_4} σ)
  (hσtr : LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_4} σ) 1) (ha : LE.le.{0} 0 a)
  (hdom :
    ∀ (z : Z),
      CVQKD.TraceClass.HermitianTC.Positive.{u_4} (HSub.hSub.{u_4, u_4, u_4} (HSMul.hSMul.{0, u_4, u_4} a σ) (W z)))
  (hmass : LE.le.{0} (∑ z, CVQKD.TraceClass.HermitianTC.realTrace.{u_4} (W z)) 1)
  (hd : LE.le.{0} (CVQKD.Parallel.Extraction.blockNorm.{u_1, u_4} fun z => HSub.hSub.{u_4, u_4, u_4} (good z) (W z)) d)
  (hbad :
    LE.le.{0}
      (CVQKD.Parallel.Extraction.blockNorm.{u_1, u_4} fun zz =>
        HSub.hSub.{u_4, u_4, u_4} (ρ zz) (CVQKD.Security.copyKey.{u_1, u_4} good zz))
      εbad) :
  LE.le.{0}
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (Norm.norm.{max (max u_2 u_3) u_4}
        (HSub.hSub.{max (max u_2 u_3) u_4, max (max u_2 u_3) u_4, max (max u_2 u_3) u_4}
          (CVQKD.Security.publicJointState.{u_1, u_2, u_3, u_4} p h ρ)
          (CVQKD.Security.publicJointIdeal.{u_1, u_2, u_3, u_4} p h ρ))))
    (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} d εbad)
      (HMul.hMul.{0, 0, 0} (1 / 2) √(HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} 2 ell) a)))
```

## CVQKD.V035Parallel.Classical.pairHash_copyKey

```lean
CVQKD.V035Parallel.Classical.pairHash_copyKey.{u_1, u_2, u_4} {Z : Type u_1} {K : Type u_2} {E : Type u_4}
  [Fintype.{u_1} Z] [Fintype.{u_2} K] [DecidableEq.{u_1 + 1} Z] [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K]
  [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E] [CompleteSpace.{u_4} E] (h : Z → K)
  (ω : Z → CVQKD.TraceClass.HermitianTC.{u_4} E) :
  Eq.{max (u_2 + 1) (u_4 + 1)} (CVQKD.Security.pairHash.{u_1, u_2, u_4} h (CVQKD.Security.copyKey.{u_1, u_4} ω))
    (CVQKD.Security.copyKey.{u_2, u_4} (CVQKD.Parallel.Extraction.pushforward.{u_1, u_2, u_4} h ω))
```

## CVQKD.V035Parallel.Classical.publicJoint_good_bound

```lean
CVQKD.V035Parallel.Classical.publicJoint_good_bound.{u_1, u_2, u_3, u_4} {Z : Type u_1} {K : Type u_2} {F : Type u_3}
  {E : Type u_4} [Fintype.{u_1} Z] [Fintype.{u_2} K] [Fintype.{u_3} F] [DecidableEq.{u_1 + 1} Z]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_3} p) (h : F → Z → K)
  (ρ : Prod.{u_1, u_1} Z Z → CVQKD.TraceClass.HermitianTC.{u_4} E) (good : Z → CVQKD.TraceClass.HermitianTC.{u_4} E)
  (εbad : ℝ)
  (hbad :
    LE.le.{0}
      (CVQKD.Parallel.Extraction.blockNorm.{u_1, u_4} fun zz =>
        HSub.hSub.{u_4, u_4, u_4} (ρ zz) (CVQKD.Security.copyKey.{u_1, u_4} good zz))
      εbad) :
  LE.le.{0}
    (HMul.hMul.{0, 0, 0} (1 / 2)
      (Norm.norm.{max (max u_2 u_3) u_4}
        (HSub.hSub.{max (max u_2 u_3) u_4, max (max u_2 u_3) u_4, max (max u_2 u_3) u_4}
          (CVQKD.Security.publicJointState.{u_1, u_2, u_3, u_4} p h ρ)
          (CVQKD.Security.publicJointIdeal.{u_1, u_2, u_3, u_4} p h ρ))))
    (HAdd.hAdd.{0, 0, 0} (CVQKD.Parallel.Extraction.secrecyDefect.{u_1, u_2, u_3, u_4} p h good) εbad)
```

## CVQKD.V035Parallel.Classical.publicJoint_good_bound._simp_1_2

```lean
CVQKD.V035Parallel.Classical.publicJoint_good_bound._simp_1_2.{u_1, u_4} {ι : Type u_1} {R : Type u_4}
  [NonUnitalNonAssocSemiring.{u_4} R] (s : Finset.{u_1} ι) (f : ι → R) (a : R) :
  Eq.{u_4 + 1} (∑ i ∈ s, HMul.hMul.{u_4, u_4, u_4} (f i) a) (HMul.hMul.{u_4, u_4, u_4} (∑ i ∈ s, f i) a)
```

## CVQKD.V035Parallel.Classical.subnormalized_reference_hashing

```lean
CVQKD.V035Parallel.Classical.subnormalized_reference_hashing.{u_1, u_2, u_3, u_4} {Z : Type u_1} {K : Type u_2}
  {F : Type u_3} {E : Type u_4} [Fintype.{u_1} Z] [Fintype.{u_2} K] [Fintype.{u_3} F] [DecidableEq.{u_1 + 1} Z]
  [DecidableEq.{u_2 + 1} K] [Nonempty.{u_2 + 1} K] [NormedAddCommGroup.{u_4} E] [InnerProductSpace.{0, u_4} ℂ E]
  [CompleteSpace.{u_4} E] (p : F → ℝ) (hp : CVQKD.Parallel.Extraction.ProbabilityWeights.{u_3} p) (h : F → Z → K)
  (hh : CVQKD.Parallel.Extraction.TwoUniversal.{u_1, u_2, u_3} p h) (W : Z → CVQKD.TraceClass.HermitianTC.{u_4} E)
  (σ : CVQKD.TraceClass.HermitianTC.{u_4} E) (a : ℝ) (hW : ∀ (z : Z), CVQKD.TraceClass.HermitianTC.Positive.{u_4} (W z))
  (hσ : CVQKD.TraceClass.HermitianTC.Positive.{u_4} σ)
  (hσtr : LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_4} σ) 1) (ha : LE.le.{0} 0 a)
  (hdom :
    ∀ (z : Z),
      CVQKD.TraceClass.HermitianTC.Positive.{u_4} (HSub.hSub.{u_4, u_4, u_4} (HSMul.hSMul.{0, u_4, u_4} a σ) (W z)))
  (hmass : LE.le.{0} (∑ z, CVQKD.TraceClass.HermitianTC.realTrace.{u_4} (W z)) 1) :
  LE.le.{0} (CVQKD.Parallel.Extraction.secrecyDefect.{u_1, u_2, u_3, u_4} p h W)
    (HMul.hMul.{0, 0, 0} (1 / 2) √(HMul.hMul.{0, 0, 0} (↑(Fintype.card.{u_2} K)) a))
```

## CVQKD.V035Parallel.Gaussian.Physical

```lean
CVQKD.V035Parallel.Gaussian.Physical (x y : ℝ) (z : ℂ) : Prop
```

## CVQKD.V035Parallel.Gaussian.concaveOn_holevoIntegrand

```lean
CVQKD.V035Parallel.Gaussian.concaveOn_holevoIntegrand {θ : ℝ} (hθ : Membership.mem.{0, 0} (Set.Ioo.{0} 0 1) θ) :
  ConcaveOn.{0, 0, 0} ℝ CVQKD.Parallel.Probability.physicalParameters fun g => CVQKD.HolevoScore.holevoIntegrand g θ
```

## CVQKD.V035Parallel.Gaussian.concaveOn_scalarHolevo

```lean
CVQKD.V035Parallel.Gaussian.concaveOn_scalarHolevo :
  ConcaveOn.{0, 0, 0} ℝ CVQKD.Parallel.Probability.physicalParameters JointHolevoPilot.scalarHolevo
```

## CVQKD.V035Parallel.Gaussian.continuousOn_scalarHolevo

```lean
CVQKD.V035Parallel.Gaussian.continuousOn_scalarHolevo :
  ContinuousOn.{0, 0} JointHolevoPilot.scalarHolevo CVQKD.Parallel.Probability.physicalParameters
```

## CVQKD.V035Parallel.Gaussian.convex_physicalParameters

```lean
CVQKD.V035Parallel.Gaussian.convex_physicalParameters : Convex.{0, 0} ℝ CVQKD.Parallel.Probability.physicalParameters
```

## CVQKD.V035Parallel.Gaussian.convex_physicalParameters._abel_1_1

```lean
CVQKD.V035Parallel.Gaussian.convex_physicalParameters._abel_1_1 ⦃g h : Fin 4 → ℝ⦄ ⦃a b : ℝ⦄
  (C : Matrix.{0, 0, 0} (Fin 2) (Fin 2) ℂ) :
  Eq.{1}
    (HSub.hSub.{0, 0, 0}
      (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a (CVQKD.HolevoScore.covarianceMatrix g))
        (HSMul.hSMul.{0, 0, 0} b (CVQKD.HolevoScore.covarianceMatrix h)))
      (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a C) (HSMul.hSMul.{0, 0, 0} b C)))
    (HAdd.hAdd.{0, 0, 0}
      (HSub.hSub.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a (CVQKD.HolevoScore.covarianceMatrix g)) (HSMul.hSMul.{0, 0, 0} a C))
      (HSub.hSub.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} b (CVQKD.HolevoScore.covarianceMatrix h))
        (HSMul.hSMul.{0, 0, 0} b C)))
```

## CVQKD.V035Parallel.Gaussian.corrSq_moments

```lean
CVQKD.V035Parallel.Gaussian.corrSq_moments (x y : ℝ) (z : ℂ) :
  Eq.{1} (CVQKD.HolevoScore.corrSq (CVQKD.V035Parallel.Gaussian.moments x y z))
    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2)
```

## CVQKD.V035Parallel.Gaussian.covarianceMatrix_combo

```lean
CVQKD.V035Parallel.Gaussian.covarianceMatrix_combo (g h : Fin 4 → ℝ) (a b : ℝ) :
  Eq.{1}
    (CVQKD.HolevoScore.covarianceMatrix (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a g) (HSMul.hSMul.{0, 0, 0} b h)))
    (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a (CVQKD.HolevoScore.covarianceMatrix g))
      (HSMul.hSMul.{0, 0, 0} b (CVQKD.HolevoScore.covarianceMatrix h)))
```

## CVQKD.V035Parallel.Gaussian.covariance_complex_entries

```lean
CVQKD.V035Parallel.Gaussian.covariance_complex_entries (x y : ℝ) (z : ℂ) :
  Eq.{1} (CVQKD.HolevoScore.covarianceMatrix (CVQKD.V035Parallel.Gaussian.moments x y z))
    (Matrix.of.{0, 0, 0}
      (Matrix.vecCons.{0} (Matrix.vecCons.{0} (↑x) (Matrix.vecCons.{0} z Matrix.vecEmpty.{0}))
        (Matrix.vecCons.{0} (Matrix.vecCons.{0} (Star.star.{0} z) (Matrix.vecCons.{0} (↑y) Matrix.vecEmpty.{0}))
          Matrix.vecEmpty.{0})))
```

## CVQKD.V035Parallel.Gaussian.determinant_moments

```lean
CVQKD.V035Parallel.Gaussian.determinant_moments (x y : ℝ) (z : ℂ) :
  Eq.{1} (CVQKD.HolevoScore.determinant (CVQKD.V035Parallel.Gaussian.moments x y z))
    (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} x y) (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2))
```

## CVQKD.V035Parallel.Gaussian.explicitGradient_bob_lower

```lean
CVQKD.V035Parallel.Gaussian.explicitGradient_bob_lower {s : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s) :
  LE.le.{0} (HDiv.hDiv.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} (s 1) (Real.log 2))) (CVQKD.HolevoScore.explicitGradient s).mB
```

## CVQKD.V035Parallel.Gaussian.explicitGradient_bob_pos

```lean
CVQKD.V035Parallel.Gaussian.explicitGradient_bob_pos {s : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s) :
  LT.lt.{0} 0 (CVQKD.HolevoScore.explicitGradient s).mB
```

## CVQKD.V035Parallel.Gaussian.explicitGradient_integral_coefficients

```lean
CVQKD.V035Parallel.Gaussian.explicitGradient_integral_coefficients {s : Fin 4 → ℝ}
  (hs : CVQKD.HolevoScore.StrictPhysical s) :
  Eq.{1} (CVQKD.HolevoScore.explicitGradient s).mA
      (HDiv.hDiv.{0, 0, 0} (∫ (θ : ℝ) in Set.Ioo.{0} 0 1, CVQKD.HolevoScore.referenceCoefficient s 0 θ) (Real.log 2)) ∧
    Eq.{1} (CVQKD.HolevoScore.explicitGradient s).mB
        (HDiv.hDiv.{0, 0, 0}
          (HAdd.hAdd.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} 1 (s 1))
            (∫ (θ : ℝ) in Set.Ioo.{0} 0 1, CVQKD.HolevoScore.referenceCoefficient s 1 θ))
          (Real.log 2)) ∧
      Eq.{1} (CVQKD.HolevoScore.explicitGradient s).qR
          (HDiv.hDiv.{0, 0, 0} (∫ (θ : ℝ) in Set.Ioo.{0} 0 1, CVQKD.HolevoScore.referenceCoefficient s 2 θ)
            (Real.log 2)) ∧
        Eq.{1} (CVQKD.HolevoScore.explicitGradient s).qI
          (HDiv.hDiv.{0, 0, 0} (∫ (θ : ℝ) in Set.Ioo.{0} 0 1, CVQKD.HolevoScore.referenceCoefficient s 3 θ)
            (Real.log 2))
```

## CVQKD.V035Parallel.Gaussian.explicitGradient_matrix_posSemidef

```lean
CVQKD.V035Parallel.Gaussian.explicitGradient_matrix_posSemidef {s : Fin 4 → ℝ}
  (hs : CVQKD.HolevoScore.StrictPhysical s) : Matrix.PosSemidef.{0, 0} (CVQKD.HolevoScore.explicitGradient s).matrix
```

## CVQKD.V035Parallel.Gaussian.holevo

```lean
CVQKD.V035Parallel.Gaussian.holevo (x y : ℝ) (z : ℂ) : ℝ
```

## CVQKD.V035Parallel.Gaussian.holevoIntegrand_le_physical_reference

```lean
CVQKD.V035Parallel.Gaussian.holevoIntegrand_le_physical_reference {s g : Fin 4 → ℝ}
  (hs : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters s)
  (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) {θ : ℝ}
  (hθ : Membership.mem.{0, 0} (Set.Ioo.{0} 0 1) θ) :
  LE.le.{0} (CVQKD.HolevoScore.holevoIntegrand g θ)
    (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.holevoIntegrand s θ)
      (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.referenceWeight s θ) (CVQKD.HolevoScore.referenceDirection s g θ)))
```

## CVQKD.V035Parallel.Gaussian.holevo_component

```lean
CVQKD.V035Parallel.Gaussian.holevo_component (Λ : CVQKD.Fock.ParameterMatrix) :
  Eq.{1}
    (CVQKD.V035Parallel.Gaussian.holevo (CVQKD.Components.aliceVariance Λ) (CVQKD.Components.bobVariance Λ)
      (CVQKD.Components.recordedCorrelation Λ))
    (CVQKD.Parallel.Probability.componentCovarianceHolevoBits Λ)
```

## CVQKD.V035Parallel.Gaussian.holevo_component_thermal_schur

```lean
CVQKD.V035Parallel.Gaussian.holevo_component_thermal_schur (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Membership.mem.{0, 0} CVQKD.Resolution.matrixBall Λ) :
  Eq.{1}
    (CVQKD.V035Parallel.Gaussian.holevo (CVQKD.Components.aliceVariance Λ) (CVQKD.Components.bobVariance Λ)
      (CVQKD.Components.recordedCorrelation Λ))
    (HDiv.hDiv.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Parallel.Probability.thermalEntropy
            (CVQKD.Components.thermalRatio (CVQKD.Components.symplecticFirst Λ)))
          (CVQKD.Parallel.Probability.thermalEntropy
            (CVQKD.Components.thermalRatio (CVQKD.Components.symplecticSecond Λ))))
        (CVQKD.Parallel.Probability.thermalEntropy
          (HSub.hSub.{0, 0, 0} 1 (HDiv.hDiv.{0, 0, 0} 1 (CVQKD.Components.schurVariance Λ)))))
      (Real.log 2))
```

## CVQKD.V035Parallel.Gaussian.holevo_entropy_formula

```lean
CVQKD.V035Parallel.Gaussian.holevo_entropy_formula {x y : ℝ} {z : ℂ} (hg : CVQKD.V035Parallel.Gaussian.Physical x y z) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.holevo x y z)
    (HDiv.hDiv.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.Parallel.Probability.bosonicEntropyNats
            (HDiv.hDiv.{0, 0, 0}
              (HSub.hSub.{0, 0, 0}
                (HSub.hSub.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0}
                    (√(HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} x y) 1) 2)
                        (HMul.hMul.{0, 0, 0} 4 (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2))))
                    x)
                  y)
                1)
              2))
          (CVQKD.Parallel.Probability.bosonicEntropyNats
            (HDiv.hDiv.{0, 0, 0}
              (HSub.hSub.{0, 0, 0}
                (HAdd.hAdd.{0, 0, 0}
                  (HSub.hSub.{0, 0, 0}
                    (√(HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} x y) 1) 2)
                        (HMul.hMul.{0, 0, 0} 4 (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2))))
                    x)
                  y)
                1)
              2)))
        (CVQKD.Parallel.Probability.bosonicEntropyNats
          (HSub.hSub.{0, 0, 0}
            (HDiv.hDiv.{0, 0, 0}
              (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} x y) (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2)) y)
            1)))
      (Real.log 2))
```

## CVQKD.V035Parallel.Gaussian.holevo_integral_full_domain

```lean
CVQKD.V035Parallel.Gaussian.holevo_integral_full_domain {g : Fin 4 → ℝ}
  (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) :
  Eq.{1} (JointHolevoPilot.scalarHolevo g)
    (HDiv.hDiv.{0, 0, 0}
      (HAdd.hAdd.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} 1 (Real.log (g 1)))
        (∫ (θ : ℝ) in Set.Ioo.{0} 0 1, CVQKD.HolevoScore.holevoIntegrand g θ))
      (Real.log 2))
```

## CVQKD.V035Parallel.Gaussian.holevo_spectral_formula

```lean
CVQKD.V035Parallel.Gaussian.holevo_spectral_formula {x y : ℝ} {z : ℂ}
  (hg : CVQKD.V035Parallel.Gaussian.Physical x y z) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.holevo x y z)
    (HDiv.hDiv.{0, 0, 0}
      (HSub.hSub.{0, 0, 0}
        (HAdd.hAdd.{0, 0, 0}
          (CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy
            (CVQKD.HolevoScore.occupationFirst (CVQKD.V035Parallel.Gaussian.moments x y z)))
          (CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy
            (CVQKD.HolevoScore.occupationSecond (CVQKD.V035Parallel.Gaussian.moments x y z))))
        (CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy
          (CVQKD.HolevoScore.occupationConditional (CVQKD.V035Parallel.Gaussian.moments x y z))))
      (Real.log 2))
```

## CVQKD.V035Parallel.Gaussian.matrix_global_affine_holevo

```lean
CVQKD.V035Parallel.Gaussian.matrix_global_affine_holevo {s g : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s)
  (hg : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters g) :
  LE.le.{0} (JointHolevoPilot.scalarHolevo g)
    (HAdd.hAdd.{0, 0, 0} (CVQKD.HolevoScore.explicitIntercept s)
      (Matrix.trace.{0, 0}
          (HMul.hMul.{0, 0, 0} (CVQKD.HolevoScore.explicitGradient s).matrix
            (CVQKD.HolevoScore.covarianceMatrix g))).re)
```

## CVQKD.V035Parallel.Gaussian.moments

```lean
CVQKD.V035Parallel.Gaussian.moments (x y : ℝ) (z : ℂ) : Fin 4 → ℝ
```

## CVQKD.V035Parallel.Gaussian.moments.eq_1

```lean
CVQKD.V035Parallel.Gaussian.moments.eq_1 (x y : ℝ) (z : ℂ) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.moments x y z)
    (Matrix.vecCons.{0} x
      (Matrix.vecCons.{0} y (Matrix.vecCons.{0} z.re (Matrix.vecCons.{0} z.im Matrix.vecEmpty.{0}))))
```

## CVQKD.V035Parallel.Gaussian.physical_iff

```lean
CVQKD.V035Parallel.Gaussian.physical_iff (x y : ℝ) (z : ℂ) :
  CVQKD.V035Parallel.Gaussian.Physical x y z ↔
    LE.le.{0} 1 x ∧
      LE.le.{0} 1 y ∧
        LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2) (HMul.hMul.{0, 0, 0} (HSub.hSub.{0, 0, 0} x 1) y) ∧
          LE.le.{0} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2) (HMul.hMul.{0, 0, 0} x (HSub.hSub.{0, 0, 0} y 1))
```

## CVQKD.V035Parallel.Gaussian.physical_iff_determinant

```lean
CVQKD.V035Parallel.Gaussian.physical_iff_determinant (x y : ℝ) (z : ℂ) :
  CVQKD.V035Parallel.Gaussian.Physical x y z ↔
    LE.le.{0} 1 x ∧
      LE.le.{0} 1 y ∧
        LE.le.{0} (Max.max.{0} x y)
          (HSub.hSub.{0, 0, 0} (HMul.hMul.{0, 0, 0} x y) (HPow.hPow.{0, 0, 0} (Norm.norm.{0} z) 2))
```

## CVQKD.V035Parallel.Gaussian.physical_iff_matrix

```lean
CVQKD.V035Parallel.Gaussian.physical_iff_matrix (x y : ℝ) (z : ℂ) :
  CVQKD.V035Parallel.Gaussian.Physical x y z ↔
    Matrix.PosSemidef.{0, 0}
        (HSub.hSub.{0, 0, 0} (CVQKD.HolevoScore.covarianceMatrix (CVQKD.V035Parallel.Gaussian.moments x y z))
          CVQKD.HolevoScore.aliceVacuumMatrix) ∧
      Matrix.PosSemidef.{0, 0}
        (HSub.hSub.{0, 0, 0} (CVQKD.HolevoScore.covarianceMatrix (CVQKD.V035Parallel.Gaussian.moments x y z))
          CVQKD.HolevoScore.bobVacuumMatrix)
```

## CVQKD.V035Parallel.Gaussian.physical_referenceWeight_nonneg

```lean
CVQKD.V035Parallel.Gaussian.physical_referenceWeight_nonneg {s : Fin 4 → ℝ}
  (hs : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters s) {θ : ℝ}
  (hθ : Membership.mem.{0, 0} (Set.Ioo.{0} 0 1) θ) : LE.le.{0} 0 (CVQKD.HolevoScore.referenceWeight s θ)
```

## CVQKD.V035Parallel.Gaussian.prescribed_physical_interior

```lean
CVQKD.V035Parallel.Gaussian.prescribed_physical_interior {x y : ℝ} {z : ℂ}
  (hg : CVQKD.V035Parallel.Gaussian.Physical x y z) {n : ℕ} (hn : LT.lt.{0} 0 n) :
  CVQKD.HolevoScore.StrictPhysical
    (CVQKD.V035Parallel.Gaussian.moments (HAdd.hAdd.{0, 0, 0} x (HDiv.hDiv.{0, 0, 0} 1 √↑n))
      (HAdd.hAdd.{0, 0, 0} y (HDiv.hDiv.{0, 0, 0} 1 √↑n)) z)
```

## CVQKD.V035Parallel.Gaussian.referenceDirection_combo_zero

```lean
CVQKD.V035Parallel.Gaussian.referenceDirection_combo_zero (g h : Fin 4 → ℝ) (a b θ : ℝ)
  (hab : Eq.{1} (HAdd.hAdd.{0, 0, 0} a b) 1) :
  Eq.{1}
    (HAdd.hAdd.{0, 0, 0}
      (HMul.hMul.{0, 0, 0} a
        (CVQKD.HolevoScore.referenceDirection
          (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a g) (HSMul.hSMul.{0, 0, 0} b h)) g θ))
      (HMul.hMul.{0, 0, 0} b
        (CVQKD.HolevoScore.referenceDirection
          (HAdd.hAdd.{0, 0, 0} (HSMul.hSMul.{0, 0, 0} a g) (HSMul.hSMul.{0, 0, 0} b h)) h θ)))
    0
```

## CVQKD.V035Parallel.Gaussian.referenceScore_bob_lower

```lean
CVQKD.V035Parallel.Gaussian.referenceScore_bob_lower {s : Fin 4 → ℝ} (hs : CVQKD.HolevoScore.StrictPhysical s) :
  LE.le.{0} (HDiv.hDiv.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} (s 1) (Real.log 2))) (CVQKD.HolevoScore.referenceScore s).mB
```

## CVQKD.V035Parallel.Gaussian.regularized_moments

```lean
CVQKD.V035Parallel.Gaussian.regularized_moments (x y : ℝ) (z : ℂ) (ε : ℝ) :
  Eq.{1} (CVQKD.HolevoScore.regularized (CVQKD.V035Parallel.Gaussian.moments x y z) ε)
    (CVQKD.V035Parallel.Gaussian.moments (HAdd.hAdd.{0, 0, 0} x ε) (HAdd.hAdd.{0, 0, 0} y ε) z)
```

## CVQKD.V035Parallel.Gaussian.regularized_physical_interior

```lean
CVQKD.V035Parallel.Gaussian.regularized_physical_interior {x y : ℝ} {z : ℂ}
  (hg : CVQKD.V035Parallel.Gaussian.Physical x y z) {ε : ℝ} (hε : LT.lt.{0} 0 ε) :
  CVQKD.HolevoScore.StrictPhysical
    (CVQKD.V035Parallel.Gaussian.moments (HAdd.hAdd.{0, 0, 0} x ε) (HAdd.hAdd.{0, 0, 0} y ε) z)
```

## CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_ae

```lean
CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_ae (M : CVQKD.HolevoScore.Score) (hM : M.psd)
  (hne : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.mA M.mB)) (n : ℕ) {η : ℝ} (hη1 : LT.lt.{0} η 1) (t u A B tau : ℝ)
  (ht : LT.lt.{0} 0 t) (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) :
  ∀ᵐ (Λ : CVQKD.Fock.ParameterMatrix) ∂CVQKD.Operator.normalizedMeasure n η,
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        HPow.hPow.{0, 0, 0}
          (Norm.norm.{0}
            (HSub.hSub.{0, 0, 0} (CVQKD.Amplitude.componentAmplitude n (M.acceptance n A B tau) Λ z)
              (CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z)))
          2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
      (CVQKD.HolevoScore.componentError t u)
```

## CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_excluded

```lean
CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_excluded (M : CVQKD.HolevoScore.Score) (hM : M.psd)
  (hne : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.mA M.mB)) (n : ℕ) (t u A B tau : ℝ) (hu : LT.lt.{0} 0 u)
  (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (hout : CVQKD.Parallel.Probability.componentParameters Λ ∉ M.region n u tau) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      HPow.hPow.{0, 0, 0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (CVQKD.Amplitude.componentAmplitude n (M.acceptance n A B tau) Λ z)
            (CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z)))
        2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (Real.exp (Neg.neg.{0} u))
```

## CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_excluded_eq_mass

```lean
CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_excluded_eq_mass (M : CVQKD.HolevoScore.Score) (n : ℕ)
  (hn : LT.lt.{0} 0 n) (t u A B tau : ℝ) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (hout : CVQKD.Parallel.Probability.componentParameters Λ ∉ M.region n u tau) :
  Eq.{1}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      HPow.hPow.{0, 0, 0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (CVQKD.Amplitude.componentAmplitude n (M.acceptance n A B tau) Λ z)
            (CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z)))
        2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (MeasureTheory.Measure.real.{0} (CVQKD.Parallel.Probability.actualRecordLaw n Λ) (M.acceptance n A B tau))
```

## CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_pointwise

```lean
CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_pointwise (M : CVQKD.HolevoScore.Score) (hM : M.psd)
  (hne : LT.lt.{0} 0 (HAdd.hAdd.{0, 0, 0} M.mA M.mB)) (n : ℕ) (t u A B tau : ℝ) (ht : LT.lt.{0} 0 t)
  (hu : LT.lt.{0} 0 u) (hun : LT.lt.{0} u (HDiv.hDiv.{0, 0, 0} (↑n) 2)) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ)))) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      HPow.hPow.{0, 0, 0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (CVQKD.Amplitude.componentAmplitude n (M.acceptance n A B tau) Λ z)
            (CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z)))
        2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (Max.max.{0} (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} t))) (Real.exp (Neg.neg.{0} u)))
```

## CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_retained

```lean
CVQKD.V035Parallel.Gaussian.selectedAmplitude_error_retained (M : CVQKD.HolevoScore.Score) (n : ℕ) (hn : LT.lt.{0} 0 n)
  (t u A B tau : ℝ) (ht : LT.lt.{0} 0 t) (Λ : CVQKD.Fock.ParameterMatrix)
  (hΛ : Matrix.PosDef.{0, 0} (HSub.hSub.{0, 0, 0} 1 (HMul.hMul.{0, 0, 0} Λ (Matrix.conjTranspose.{0, 0, 0} Λ))))
  (hin : Membership.mem.{0, 0} (M.region n u tau) (CVQKD.Parallel.Probability.componentParameters Λ)) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      HPow.hPow.{0, 0, 0}
        (Norm.norm.{0}
          (HSub.hSub.{0, 0, 0} (CVQKD.Amplitude.componentAmplitude n (M.acceptance n A B tau) Λ z)
            (CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z)))
        2 ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (HMul.hMul.{0, 0, 0} 2 (Real.exp (Neg.neg.{0} t)))
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_eq_rankOne

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_eq_rankOne (s : Fin 4 → ℝ) (θ : ℝ) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.tangentIntegrandScore s θ).matrix
    (HSMul.hSMul.{0, 0, 0} (CVQKD.HolevoScore.referenceWeight s θ)
      (Matrix.vecMulVec.{0, 0, 0} (CVQKD.V035Parallel.Gaussian.tangentRankOneVector s θ)
        (Star.star.{0} (CVQKD.V035Parallel.Gaussian.tangentRankOneVector s θ))))
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_eq_rankOne._simp_1_5

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_eq_rankOne._simp_1_5.{u_1} {α : Type u_1} [DivisionMonoid.{u_1} α]
  (a : α) (n : ℕ) :
  Eq.{u_1 + 1} (Inv.inv.{u_1} (HPow.hPow.{u_1, 0, u_1} a n)) (HPow.hPow.{u_1, 0, u_1} (Inv.inv.{u_1} a) n)
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_posSemidef

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandMatrix_posSemidef {s : Fin 4 → ℝ}
  (hs : Membership.mem.{0, 0} CVQKD.Parallel.Probability.physicalParameters s) {θ : ℝ}
  (hθ : Membership.mem.{0, 0} (Set.Ioo.{0} 0 1) θ) :
  Matrix.PosSemidef.{0, 0} (CVQKD.V035Parallel.Gaussian.tangentIntegrandScore s θ).matrix
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandScore

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandScore (s : Fin 4 → ℝ) (θ : ℝ) : CVQKD.HolevoScore.Score
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandScore._proof_1

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandScore._proof_1 : NeZero.{0} (HAdd.hAdd.{0, 0, 0} 3 1)
```

## CVQKD.V035Parallel.Gaussian.tangentIntegrandScore.eq_1

```lean
CVQKD.V035Parallel.Gaussian.tangentIntegrandScore.eq_1 (s : Fin 4 → ℝ) (θ : ℝ) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.tangentIntegrandScore s θ)
    { mA := CVQKD.HolevoScore.referenceCoefficient s 0 θ, mB := CVQKD.HolevoScore.referenceCoefficient s 1 θ,
      qR := CVQKD.HolevoScore.referenceCoefficient s 2 θ, qI := CVQKD.HolevoScore.referenceCoefficient s 3 θ }
```

## CVQKD.V035Parallel.Gaussian.tangentRankOneVector

```lean
CVQKD.V035Parallel.Gaussian.tangentRankOneVector (s : Fin 4 → ℝ) (θ : ℝ) : Fin 2 → ℂ
```

## CVQKD.V035Parallel.Gaussian.tangentRankOneVector.eq_1

```lean
CVQKD.V035Parallel.Gaussian.tangentRankOneVector.eq_1 (s : Fin 4 → ℝ) (θ : ℝ) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.tangentRankOneVector s θ)
    (Matrix.vecCons.{0}
      { re := HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} (s 2)) (HSub.hSub.{0, 0, 0} (s 0) θ),
        im := HDiv.hDiv.{0, 0, 0} (Neg.neg.{0} (s 3)) (HSub.hSub.{0, 0, 0} (s 0) θ) }
      (Matrix.vecCons.{0} 1 Matrix.vecEmpty.{0}))
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy (N : ℝ) : ℝ
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy.eq_1

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy.eq_1 (N : ℝ) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy N)
    (∑' (k : ℕ),
      HMul.hMul.{0, 0, 0} (CVQKD.Components.thermalWeight (HDiv.hDiv.{0, 0, 0} N (HAdd.hAdd.{0, 0, 0} N 1)) k)
        (Neg.neg.{0} (Real.log (CVQKD.Components.thermalWeight (HDiv.hDiv.{0, 0, 0} N (HAdd.hAdd.{0, 0, 0} N 1)) k))))
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq {N : ℝ} (hN : LE.le.{0} 0 N) :
  Eq.{1} (CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy N) (CVQKD.Parallel.Probability.bosonicEntropyNats N)
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_1

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_1.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 2]
  [NeZero.{u_2} 2] : Eq.{1} (Eq.{u_2 + 1} 2 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_2

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_2.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 3]
  [NeZero.{u_2} 3] : Eq.{1} (Eq.{u_2 + 1} 3 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_3

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_3.{u_2} {α : Type u_2} [Zero.{u_2} α] [OfNat.{u_2} α 4]
  [NeZero.{u_2} 4] : Eq.{1} (Eq.{u_2 + 1} 4 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_4

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_4.{u_1} {M₀ : Type u_1} [Mul.{u_1} M₀] [Zero.{u_1} M₀]
  [NoZeroDivisors.{u_1} M₀] {a b : M₀} (ha : Ne.{u_1 + 1} a 0) (hb : Ne.{u_1 + 1} b 0) :
  Eq.{1} (Eq.{u_1 + 1} (HMul.hMul.{u_1, u_1, u_1} a b) 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_5

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_5.{u_1} {M₀ : Type u_1} [MonoidWithZero.{u_1} M₀] {a : M₀}
  [IsReduced.{u_1} M₀] (n : ℕ) (h : Ne.{u_1 + 1} a 0) : Eq.{1} (Eq.{u_1 + 1} (HPow.hPow.{u_1, 0, u_1} a n) 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_6

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_6.{u_3} {G₀ : Type u_3} [GroupWithZero.{u_3} G₀] {a : G₀}
  (n : ℤ) : Ne.{u_3 + 1} a 0 → Eq.{1} (Eq.{u_3 + 1} (HPow.hPow.{u_3, 0, u_3} a n) 0) False
```

## CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_7

```lean
CVQKD.V035Parallel.Gaussian.thermalSpectralEntropy_eq._simp_1_7.{u_1} {R : Type u_1} [AddMonoidWithOne.{u_1} R]
  [CharZero.{u_1} R] (n : ℕ) : Eq.{1} (Eq.{u_1 + 1} (HAdd.hAdd.{u_1, u_1, u_1} (↑n) 1) 0) False
```

## CVQKD.V035Parallel.Gaussian.thermal_occupations_nonnegative

```lean
CVQKD.V035Parallel.Gaussian.thermal_occupations_nonnegative {x y : ℝ} {z : ℂ}
  (hg : CVQKD.V035Parallel.Gaussian.Physical x y z) :
  LE.le.{0} 0 (CVQKD.HolevoScore.occupationFirst (CVQKD.V035Parallel.Gaussian.moments x y z)) ∧
    LE.le.{0} 0 (CVQKD.HolevoScore.occupationSecond (CVQKD.V035Parallel.Gaussian.moments x y z)) ∧
      LE.le.{0} 0 (CVQKD.HolevoScore.occupationConditional (CVQKD.V035Parallel.Gaussian.moments x y z))
```

## CVQKD.V035Parallel.Optical.FullRecordProperties

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] (n : ℕ)
  (μ : MeasureTheory.Measure.{u_4} L) (s : L → ℝ) (σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E)
  (Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E) (ε d : ℝ) : Prop
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.casesOn

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.casesOn.{u, u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  {motive : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d → Sort u}
  (t : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d)
  (mk :
    (witness_integrable : MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n)) →
      (witness_positive :
          ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
            CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z)) →
        (witness_mass :
            LE.le.{0}
              (∫ (z : CVQKD.VirtualSymmetry.Records n),
                CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
              1) →
          (error_integrable :
              MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
                (CVQKD.VirtualSymmetry.recordMeasure n)) →
            (error_le :
                LE.le.{0}
                  (∫ (z : CVQKD.VirtualSymmetry.Records n),
                    Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
                  ε) →
              (component_measurable : MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ) →
                (component_subnormalized :
                    ∀ᵐ (l : L) ∂μ,
                      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
                        LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1) →
                  (reference_fiber_integrable :
                      ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                        MeasureTheory.Integrable.{u_3, u_4}
                          (fun l =>
                            HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                          μ) →
                    (reference_integrable :
                        MeasureTheory.Integrable.{u_3, 0}
                          (fun y =>
                            CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                              (fun l =>
                                HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                              μ)
                          MeasureTheory.MeasureSpace.volume.{0}) →
                      (reference_positive :
                          ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                            CVQKD.TraceClass.HermitianTC.Positive.{u_3}
                              (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                (fun l =>
                                  HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                    (σPrime l))
                                μ)) →
                        (reference_mass :
                            LE.le.{0}
                              (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
                                CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                    (fun l =>
                                      HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                        (σPrime l))
                                    μ))
                              1) →
                          (marginal_le :
                              ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                                LE.le.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                    (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3}
                                      (fun x => W (Prod.mk.{0, 0} x y)) MeasureTheory.MeasureSpace.volume.{0}))
                                  (HSMul.hSMul.{0, u_3, u_3} d
                                    (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                        (fun l =>
                                          HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                            (σPrime l))
                                        μ)))) →
                            motive
                              (CVQKD.V035Parallel.Optical.FullRecordProperties.mk.{u_3, u_4} witness_integrable
                                witness_positive witness_mass error_integrable error_le component_measurable
                                component_subnormalized reference_fiber_integrable reference_integrable
                                reference_positive reference_mass marginal_le)) :
  motive t
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.component_measurable

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.component_measurable.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.component_subnormalized

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.component_subnormalized.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  ∀ᵐ (l : L) ∂μ,
    CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
      LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.congr_simp

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.congr_simp.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] (n : ℕ)
  (μ μ✝ : MeasureTheory.Measure.{u_4} L) (e_μ : Eq.{u_4 + 1} μ μ✝) (s s✝ : L → ℝ) (e_s : Eq.{u_4 + 1} s s✝)
  (σPrime σPrime✝ : L → CVQKD.TraceClass.HermitianTC.{u_3} E) (e_σPrime : Eq.{max (u_3 + 1) (u_4 + 1)} σPrime σPrime✝)
  (Ω Ω✝ : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E) (e_Ω : Eq.{u_3 + 1} Ω Ω✝)
  (W W✝ : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E) (e_W : Eq.{u_3 + 1} W W✝) (ε ε✝ : ℝ)
  (e_ε : Eq.{1} ε ε✝) (d d✝ : ℝ) (e_d : Eq.{1} d d✝) :
  Eq.{1} (CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d)
    (CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ✝ s✝ σPrime✝ Ω✝ W✝ ε✝ d✝)
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.error_integrable

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.error_integrable.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
    (CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.error_le

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.error_le.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
    ε
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.marginal_le

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.marginal_le.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
    LE.le.{u_3}
      (CVQKD.TraceClass.HermitianTC.operator.{u_3}
        (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3} (fun x => W (Prod.mk.{0, 0} x y))
          MeasureTheory.MeasureSpace.volume.{0}))
      (HSMul.hSMul.{0, u_3, u_3} d
        (CVQKD.TraceClass.HermitianTC.operator.{u_3}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
            (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)))
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.mk

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.mk.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (witness_integrable : MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n))
  (witness_positive :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z))
  (witness_mass :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (error_integrable :
    MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
      (CVQKD.VirtualSymmetry.recordMeasure n))
  (error_le :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      ε)
  (component_measurable : MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ)
  (component_subnormalized :
    ∀ᵐ (l : L) ∂μ,
      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
        LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1)
  (reference_fiber_integrable :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      MeasureTheory.Integrable.{u_3, u_4}
        (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
  (reference_integrable :
    MeasureTheory.Integrable.{u_3, 0}
      (fun y =>
        CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
          (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
      MeasureTheory.MeasureSpace.volume.{0})
  (reference_positive :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      CVQKD.TraceClass.HermitianTC.Positive.{u_3}
        (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
          (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ))
  (reference_mass :
    LE.le.{0}
      (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
            (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ))
      1)
  (marginal_le :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{u_3}
        (CVQKD.TraceClass.HermitianTC.operator.{u_3}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3} (fun x => W (Prod.mk.{0, 0} x y))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, u_3, u_3} d
          (CVQKD.TraceClass.HermitianTC.operator.{u_3}
            (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
              (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)))) :
  CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.mk._flat_ctor

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.mk._flat_ctor.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (witness_integrable : MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n))
  (witness_positive :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z))
  (witness_mass :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  (error_integrable :
    MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
      (CVQKD.VirtualSymmetry.recordMeasure n))
  (error_le :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      ε)
  (component_measurable : MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ)
  (component_subnormalized :
    ∀ᵐ (l : L) ∂μ,
      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
        LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1)
  (reference_fiber_integrable :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      MeasureTheory.Integrable.{u_3, u_4}
        (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
  (reference_integrable :
    MeasureTheory.Integrable.{u_3, 0}
      (fun y =>
        CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
          (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
      MeasureTheory.MeasureSpace.volume.{0})
  (reference_positive :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      CVQKD.TraceClass.HermitianTC.Positive.{u_3}
        (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
          (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ))
  (reference_mass :
    LE.le.{0}
      (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
            (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ))
      1)
  (marginal_le :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{u_3}
        (CVQKD.TraceClass.HermitianTC.operator.{u_3}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3} (fun x => W (Prod.mk.{0, 0} x y))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, u_3, u_3} d
          (CVQKD.TraceClass.HermitianTC.operator.{u_3}
            (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
              (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)))) :
  CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.rec

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.rec.{u, u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  {motive : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d → Sort u}
  (mk :
    (witness_integrable : MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n)) →
      (witness_positive :
          ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
            CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z)) →
        (witness_mass :
            LE.le.{0}
              (∫ (z : CVQKD.VirtualSymmetry.Records n),
                CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
              1) →
          (error_integrable :
              MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
                (CVQKD.VirtualSymmetry.recordMeasure n)) →
            (error_le :
                LE.le.{0}
                  (∫ (z : CVQKD.VirtualSymmetry.Records n),
                    Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
                  ε) →
              (component_measurable : MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ) →
                (component_subnormalized :
                    ∀ᵐ (l : L) ∂μ,
                      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
                        LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1) →
                  (reference_fiber_integrable :
                      ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                        MeasureTheory.Integrable.{u_3, u_4}
                          (fun l =>
                            HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                          μ) →
                    (reference_integrable :
                        MeasureTheory.Integrable.{u_3, 0}
                          (fun y =>
                            CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                              (fun l =>
                                HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                              μ)
                          MeasureTheory.MeasureSpace.volume.{0}) →
                      (reference_positive :
                          ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                            CVQKD.TraceClass.HermitianTC.Positive.{u_3}
                              (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                (fun l =>
                                  HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                    (σPrime l))
                                μ)) →
                        (reference_mass :
                            LE.le.{0}
                              (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
                                CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                    (fun l =>
                                      HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                        (σPrime l))
                                    μ))
                              1) →
                          (marginal_le :
                              ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                                LE.le.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                    (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3}
                                      (fun x => W (Prod.mk.{0, 0} x y)) MeasureTheory.MeasureSpace.volume.{0}))
                                  (HSMul.hSMul.{0, u_3, u_3} d
                                    (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                        (fun l =>
                                          HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                            (σPrime l))
                                        μ)))) →
                            motive
                              (CVQKD.V035Parallel.Optical.FullRecordProperties.mk.{u_3, u_4} witness_integrable
                                witness_positive witness_mass error_integrable error_le component_measurable
                                component_subnormalized reference_fiber_integrable reference_integrable
                                reference_positive reference_mass marginal_le))
  (t : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) : motive t
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.recOn

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.recOn.{u, u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  {motive : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d → Sort u}
  (t : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d)
  (mk :
    (witness_integrable : MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n)) →
      (witness_positive :
          ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
            CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z)) →
        (witness_mass :
            LE.le.{0}
              (∫ (z : CVQKD.VirtualSymmetry.Records n),
                CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
              1) →
          (error_integrable :
              MeasureTheory.Integrable.{0, 0} (fun z => Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)))
                (CVQKD.VirtualSymmetry.recordMeasure n)) →
            (error_le :
                LE.le.{0}
                  (∫ (z : CVQKD.VirtualSymmetry.Records n),
                    Norm.norm.{u_3} (HSub.hSub.{u_3, u_3, u_3} (Ω z) (W z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
                  ε) →
              (component_measurable : MeasureTheory.AEStronglyMeasurable.{u_4, u_3} σPrime μ) →
                (component_subnormalized :
                    ∀ᵐ (l : L) ∂μ,
                      CVQKD.TraceClass.HermitianTC.Positive.{u_3} (σPrime l) ∧
                        LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (σPrime l)) 1) →
                  (reference_fiber_integrable :
                      ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                        MeasureTheory.Integrable.{u_3, u_4}
                          (fun l =>
                            HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                          μ) →
                    (reference_integrable :
                        MeasureTheory.Integrable.{u_3, 0}
                          (fun y =>
                            CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                              (fun l =>
                                HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l))
                              μ)
                          MeasureTheory.MeasureSpace.volume.{0}) →
                      (reference_positive :
                          ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                            CVQKD.TraceClass.HermitianTC.Positive.{u_3}
                              (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                (fun l =>
                                  HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                    (σPrime l))
                                μ)) →
                        (reference_mass :
                            LE.le.{0}
                              (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
                                CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                    (fun l =>
                                      HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                        (σPrime l))
                                    μ))
                              1) →
                          (marginal_le :
                              ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
                                LE.le.{u_3}
                                  (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                    (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, u_3}
                                      (fun x => W (Prod.mk.{0, 0} x y)) MeasureTheory.MeasureSpace.volume.{0}))
                                  (HSMul.hSMul.{0, u_3, u_3} d
                                    (CVQKD.TraceClass.HermitianTC.operator.{u_3}
                                      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
                                        (fun l =>
                                          HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y)
                                            (σPrime l))
                                        μ)))) →
                            motive
                              (CVQKD.V035Parallel.Optical.FullRecordProperties.mk.{u_3, u_4} witness_integrable
                                witness_positive witness_mass error_integrable error_le component_measurable
                                component_subnormalized reference_fiber_integrable reference_integrable
                                reference_positive reference_mass marginal_le)) :
  motive t
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.reference_fiber_integrable

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.reference_fiber_integrable.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
    MeasureTheory.Integrable.{u_3, u_4}
      (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.reference_integrable

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.reference_integrable.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  MeasureTheory.Integrable.{u_3, 0}
    (fun y =>
      CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
        (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
    MeasureTheory.MeasureSpace.volume.{0}
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.reference_mass

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.reference_mass.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  LE.le.{0}
    (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_3}
        (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
          (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ))
    1
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.reference_positive

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.reference_positive.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
    CVQKD.TraceClass.HermitianTC.Positive.{u_3}
      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_3}
        (fun l => HSMul.hSMul.{0, u_3, u_3} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σPrime l)) μ)
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.witness_integrable

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.witness_integrable.{u_3, u_4} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4}
  [MeasurableSpace.{u_4} L] {n : ℕ} {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ}
  {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  MeasureTheory.Integrable.{u_3, 0} W (CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.witness_mass

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.witness_mass.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_3} (W z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
    1
```

## CVQKD.V035Parallel.Optical.FullRecordProperties.witness_positive

```lean
CVQKD.V035Parallel.Optical.FullRecordProperties.witness_positive.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L] {n : ℕ}
  {μ : MeasureTheory.Measure.{u_4} L} {s : L → ℝ} {σPrime : L → CVQKD.TraceClass.HermitianTC.{u_3} E}
  {Ω W : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_3} E} {ε d : ℝ}
  (self : CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s σPrime Ω W ε d) :
  ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
    CVQKD.TraceClass.HermitianTC.Positive.{u_3} (W z)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude (n : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) (z : CVQKD.VirtualSymmetry.Records n) :
  ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude._proof_1

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude._proof_1 (n : ℕ)
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) : IsBoundedSMul.{0, 0} ℂ ℂ
```

## CVQKD.V035Parallel.Optical.measuredAmplitude._proof_2

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude._proof_2 (n : ℕ)
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) :
  IsBoundedSMul.{0, 0} ℂ ↥(CVQKD.Fock.Space.{0} (CVQKD.Purification.ABModes n))
```

## CVQKD.V035Parallel.Optical.measuredAmplitude._proof_3

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude._proof_3 (n : ℕ) : CompleteSpace.{0} ↥(lp.{0, 0} (fun x => ℂ) 2)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude._proof_4

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude._proof_4 (n : ℕ)
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Fock.PhysicalModes n)) : IsBoundedSMul.{0, 0} ℂ ℂ
```

## CVQKD.V035Parallel.Optical.measuredAmplitude._proof_5

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude._proof_5 (n : ℕ)
  (i : CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) : IsBoundedSMul.{0, 0} ℂ ↥(lp.{0, 0} (fun x => ℂ) 2)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude.eq_1

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude.eq_1 (n : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) (z : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredAmplitude n A ψ z)
    (Set.indicator.{0, 0} A
      (fun z =>
        HSMul.hSMul.{0, 0, 0} (Inv.inv.{0} (HPow.hPow.{0, 0, 0} (↑Real.pi) n))
          ((CVQKD.Heterodyne.eveBra.{0, 0}
              (CVQKD.Heterodyne.opticalCoherent.{0} (CVQKD.Heterodyne.recordAmplitude n z.1 z.2)))
            ((CVQKD.Purification.physicalEveEquiv n) ψ)))
      z)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude_memLp

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude_memLp (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  MeasureTheory.MemLp.{0, 0} (CVQKD.V035Parallel.Optical.measuredAmplitude n A ψ) 2
    (CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.measuredAmplitude_memLp._simp_1_1

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude_memLp._simp_1_1 (n : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) (z : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1}
    (CVQKD.Heterodyne.acceptedDensity.{0} n A
      ((CVQKD.Purification.physicalToEve n) (CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0} ψ)) z)
    (CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0} (CVQKD.V035Parallel.Optical.measuredAmplitude n A ψ z))
```

## CVQKD.V035Parallel.Optical.measuredAmplitude_rankOne

```lean
CVQKD.V035Parallel.Optical.measuredAmplitude_rankOne (n : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) (z : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1} (CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0} (CVQKD.V035Parallel.Optical.measuredAmplitude n A ψ z))
    (CVQKD.Heterodyne.acceptedDensity.{0} n A
      ((CVQKD.Purification.physicalToEve n) (CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0} ψ)) z)
```

## CVQKD.V035Parallel.Optical.measuredL2

```lean
CVQKD.V035Parallel.Optical.measuredL2 (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)} (hA : MeasurableSet.{0} A)
  (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  ↥(MeasureTheory.Lp.{0, 0} (↥(CVQKD.VirtualSymmetry.CanonicalCopy n)) 2 (CVQKD.VirtualSymmetry.recordMeasure n))
```

## CVQKD.V035Parallel.Optical.measuredL2._proof_1

```lean
CVQKD.V035Parallel.Optical.measuredL2._proof_1 : (HAdd.hAdd.{0, 0, 0} 1 1).AtLeastTwo
```

## CVQKD.V035Parallel.Optical.measuredL2.congr_simp

```lean
CVQKD.V035Parallel.Optical.measuredL2.congr_simp (n : ℕ) {A A✝ : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (e_A : Eq.{1} A A✝) (hA : MeasurableSet.{0} A) (ψ ψ✝ : ↥(CVQKD.Resolution.PhysicalSpace n)) (e_ψ : Eq.{1} ψ ψ✝) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredL2 n hA ψ)
    (CVQKD.V035Parallel.Optical.measuredL2 n (Eq.ndrec.{0, 1} hA e_A) ψ✝)
```

## CVQKD.V035Parallel.Optical.measuredL2Map

```lean
CVQKD.V035Parallel.Optical.measuredL2Map (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) :
  ContinuousLinearMap.{0, 0, 0, 0} (RingHom.id.{0} ℂ) ↥(CVQKD.Resolution.PhysicalSpace n)
    ↥(MeasureTheory.Lp.{0, 0} (↥(CVQKD.VirtualSymmetry.CanonicalCopy n)) 2 (CVQKD.VirtualSymmetry.recordMeasure n))
```

## CVQKD.V035Parallel.Optical.measuredL2Map._proof_1

```lean
CVQKD.V035Parallel.Optical.measuredL2Map._proof_1 (n : ℕ) :
  IsTopologicalAddGroup.{0} ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)
```

## CVQKD.V035Parallel.Optical.measuredL2Map._proof_2

```lean
CVQKD.V035Parallel.Optical.measuredL2Map._proof_2 (n : ℕ) : IsBoundedSMul.{0, 0} ℂ ↥(lp.{0, 0} (fun x => ℂ) 2)
```

## CVQKD.V035Parallel.Optical.measuredL2Map._proof_3

```lean
CVQKD.V035Parallel.Optical.measuredL2Map._proof_3 (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ φ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredL2 n hA (HAdd.hAdd.{0, 0, 0} ψ φ))
    (HAdd.hAdd.{0, 0, 0} (CVQKD.V035Parallel.Optical.measuredL2 n hA ψ) (CVQKD.V035Parallel.Optical.measuredL2 n hA φ))
```

## CVQKD.V035Parallel.Optical.measuredL2Map._proof_4

```lean
CVQKD.V035Parallel.Optical.measuredL2Map._proof_4 (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (c : ℂ) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredL2 n hA (HSMul.hSMul.{0, 0, 0} c ψ))
    (HSMul.hSMul.{0, 0, 0} ((RingHom.id.{0} ℂ) c) (CVQKD.V035Parallel.Optical.measuredL2 n hA ψ))
```

## CVQKD.V035Parallel.Optical.measuredL2Map._proof_5

```lean
CVQKD.V035Parallel.Optical.measuredL2Map._proof_5 (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  LE.le.{0}
    (Norm.norm.{0}
      ((LinearMap.mk.{0, 0, 0, 0}
          (AddHom.mk.{0, 0} (CVQKD.V035Parallel.Optical.measuredL2 n hA)
            (CVQKD.V035Parallel.Optical.measuredL2Map._proof_3 n hA))
          (CVQKD.V035Parallel.Optical.measuredL2Map._proof_4 n hA))
        ψ))
    (HMul.hMul.{0, 0, 0} 1 (Norm.norm.{0} ψ))
```

## CVQKD.V035Parallel.Optical.measuredL2Map.congr_simp

```lean
CVQKD.V035Parallel.Optical.measuredL2Map.congr_simp (n : ℕ) {A A✝ : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (e_A : Eq.{1} A A✝) (hA : MeasurableSet.{0} A) :
  Eq.{1} (CVQKD.V035Parallel.Optical.measuredL2Map n hA)
    (CVQKD.V035Parallel.Optical.measuredL2Map n (Eq.ndrec.{0, 1} hA e_A))
```

## CVQKD.V035Parallel.Optical.measuredL2Map_expansion

```lean
CVQKD.V035Parallel.Optical.measuredL2Map_expansion.{u_1} {P : Type u_1} [MeasurableSpace.{u_1} P]
  {ν : MeasureTheory.Measure.{u_1} P} (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)} (hA : MeasurableSet.{0} A)
  (a : P → ℂ) (φ : P → ↥(CVQKD.Resolution.PhysicalSpace n)) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n))
  (hi : MeasureTheory.Integrable.{0, u_1} (fun p => HSMul.hSMul.{0, 0, 0} (a p) (φ p)) ν)
  (he : Eq.{1} (∫ (p : P), HSMul.hSMul.{0, 0, 0} (a p) (φ p) ∂ν) ψ) :
  Eq.{1} (∫ (p : P), HSMul.hSMul.{0, 0, 0} (a p) ((CVQKD.V035Parallel.Optical.measuredL2Map n hA) (φ p)) ∂ν)
    ((CVQKD.V035Parallel.Optical.measuredL2Map n hA) ψ)
```

## CVQKD.V035Parallel.Optical.measuredL2_ae

```lean
CVQKD.V035Parallel.Optical.measuredL2_ae (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  ↑↑(CVQKD.V035Parallel.Optical.measuredL2 n hA ψ) =ᵐ[CVQKD.VirtualSymmetry.recordMeasure n]
    CVQKD.V035Parallel.Optical.measuredAmplitude n A ψ
```

## CVQKD.V035Parallel.Optical.measuredL2_norm_le

```lean
CVQKD.V035Parallel.Optical.measuredL2_norm_le (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  LE.le.{0} (Norm.norm.{0} (CVQKD.V035Parallel.Optical.measuredL2 n hA ψ)) (Norm.norm.{0} ψ)
```

## CVQKD.V035Parallel.Optical.measuredL2_norm_sq

```lean
CVQKD.V035Parallel.Optical.measuredL2_norm_sq (n : ℕ) {A : Set.{0} (CVQKD.VirtualSymmetry.Records n)}
  (hA : MeasurableSet.{0} A) (ψ : ↥(CVQKD.Resolution.PhysicalSpace n)) :
  Eq.{1} (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (CVQKD.V035Parallel.Optical.measuredL2 n hA ψ)) 2)
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      CVQKD.TraceClass.HermitianTC.realTrace.{0}
        (CVQKD.Heterodyne.acceptedDensity.{0} n A
          ((CVQKD.Purification.physicalToEve n) (CVQKD.TraceClass.HermitianTC.rankOneHermitian.{0} ψ))
          z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.projectedCompression

```lean
CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} {H : Type u_1} {Q : Type u_2} [NormedAddCommGroup.{u_1} H]
  [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q] [InnerProductSpace.{0, u_2} ℂ Q]
  [CompleteSpace.{u_2} Q] (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H) :
  ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} ℝ) (CVQKD.TraceClass.HermitianTC.{u_1} H)
    (CVQKD.TraceClass.HermitianTC.{u_2} Q)
```

## CVQKD.V035Parallel.Optical.projectedCompression._proof_1

```lean
CVQKD.V035Parallel.Optical.projectedCompression._proof_1 : RingHomInvPair.{0, 0} (starRingEnd.{0} ℂ) (starRingEnd.{0} ℂ)
```

## CVQKD.V035Parallel.Optical.projectedCompression._proof_2

```lean
CVQKD.V035Parallel.Optical.projectedCompression._proof_2 : RingHomIsometric.{0, 0} (RingHom.id.{0} ℂ)
```

## CVQKD.V035Parallel.Optical.projectedCompression._proof_3

```lean
CVQKD.V035Parallel.Optical.projectedCompression._proof_3.{u_1} {H : Type u_1} [NormedAddCommGroup.{u_1} H]
  [InnerProductSpace.{0, u_1} ℂ H] : SMulCommClass.{0, 0, u_1} ℂ ℂ H
```

## CVQKD.V035Parallel.Optical.projectedCompression._proof_4

```lean
CVQKD.V035Parallel.Optical.projectedCompression._proof_4.{u_1} {H : Type u_1} [NormedAddCommGroup.{u_1} H]
  [InnerProductSpace.{0, u_1} ℂ H] : ContinuousConstSMul.{0, u_1} ℂ H
```

## CVQKD.V035Parallel.Optical.projectedCompression._proof_5

```lean
CVQKD.V035Parallel.Optical.projectedCompression._proof_5.{u_1} {H : Type u_1} [NormedAddCommGroup.{u_1} H] :
  ContinuousAdd.{u_1} H
```

## CVQKD.V035Parallel.Optical.projectedCompression_amplification_block

```lean
CVQKD.V035Parallel.Optical.projectedCompression_amplification_block.{u_1, u_2, u_4} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] {J : Type u_4} [Fintype.{u_4} J]
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  (T : ↥(CVQKD.TraceClass.TC.{max u_1 u_4} (CVQKD.TraceClass.Blocks.{u_4, u_1} J H))) (a b : J) :
  Eq.{u_2 + 1}
    (CVQKD.TraceClass.block.{u_4, u_2}
      ((CVQKD.TraceClass.crossMap.{max u_1 u_4, max u_2 u_4}
          (CVQKD.TraceClass.onOutput.{u_4, u_1, u_2}
            (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V)))
          (CVQKD.TraceClass.onOutput.{u_4, u_1, u_2}
            (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V))))
        T)
      a b)
    ((CVQKD.TraceClass.crossMap.{u_1, u_2}
        (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V))
        (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V)))
      (CVQKD.TraceClass.block.{u_4, u_1} T a b))
```

## CVQKD.V035Parallel.Optical.projectedCompression_amplification_positive

```lean
CVQKD.V035Parallel.Optical.projectedCompression_amplification_positive.{u_1, u_2, u_4} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] {J : Type u_4} [Fintype.{u_4} J]
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  (T : ↥(CVQKD.TraceClass.TC.{max u_1 u_4} (CVQKD.TraceClass.Blocks.{u_4, u_1} J H)))
  (hT : ContinuousLinearMap.IsPositive.{0, max u_1 u_4} ↑T) :
  ContinuousLinearMap.IsPositive.{0, max u_2 u_4}
    ↑((CVQKD.TraceClass.crossMap.{max u_1 u_4, max u_2 u_4}
          (CVQKD.TraceClass.onOutput.{u_4, u_1, u_2}
            (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V)))
          (CVQKD.TraceClass.onOutput.{u_4, u_1, u_2}
            (ContinuousLinearMap.adjoint.{0, u_2, u_1} (LinearIsometry.toContinuousLinearMap.{0, 0, u_2, u_1} V))))
        T)
```

## CVQKD.V035Parallel.Optical.projectedCompression_canonicalDensity

```lean
CVQKD.V035Parallel.Optical.projectedCompression_canonicalDensity.{u_3} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] (n K : ℕ) (A : Set.{0} (CVQKD.VirtualSymmetry.Records n))
  (ρ :
    CVQKD.TraceClass.HermitianTC.{u_3}
      ↥(CVQKD.Purification.EveSpace.{0, u_3} (CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) E))
  (z : CVQKD.VirtualSymmetry.Records n) :
  Eq.{1}
    ((CVQKD.V035Parallel.Optical.projectedCompression.{0, 0}
        (CVQKD.Purification.cutoffInclude.{0} (CVQKD.Purification.ABModes n) K))
      (CVQKD.Heterodyne.acceptedDensity.{0} n A (CVQKD.VirtualSymmetry.canonicalInput.{u_3} n K ρ) z))
    (CVQKD.VirtualSymmetry.canonicalDensity.{u_3} n K A ρ z)
```

## CVQKD.V035Parallel.Optical.projectedCompression_densityIntegral

```lean
CVQKD.V035Parallel.Optical.projectedCompression_densityIntegral.{u_1, u_2, u_4} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] {X : Type u_4} [MeasurableSpace.{u_4} X]
  [TopologicalSpace.SeparableSpace.{u_1} H] [TopologicalSpace.SeparableSpace.{u_2} Q]
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H) {μ : MeasureTheory.Measure.{u_4} X}
  {f : X → CVQKD.TraceClass.HermitianTC.{u_1} H} (hf : MeasureTheory.Integrable.{u_1, u_4} f μ)
  (hp : ∀ᵐ (x : X) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_1} (f x)) :
  Eq.{u_2 + 1}
    ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V)
      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_1} f μ))
    (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_2}
      (fun x => (CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) (f x)) μ)
```

## CVQKD.V035Parallel.Optical.projectedCompression_finite_integral

```lean
CVQKD.V035Parallel.Optical.projectedCompression_finite_integral.{u_1, u_2, u_4} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] {X : Type u_4} [MeasurableSpace.{u_4} X]
  [TopologicalSpace.SeparableSpace.{u_1} H] [TopologicalSpace.SeparableSpace.{u_2} Q]
  [CompleteSpace.{u_2} (CVQKD.TraceClass.HermitianTC.{u_2} Q)]
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H) {μ : MeasureTheory.Measure.{u_4} X}
  {f : X → CVQKD.TraceClass.HermitianTC.{u_1} H} (hf : MeasureTheory.Integrable.{u_1, u_4} f μ)
  (hp : ∀ᵐ (x : X) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_1} (f x)) :
  Eq.{u_2 + 1}
    ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V)
      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_1} f μ))
    (∫ (x : X), (CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) (f x) ∂μ)
```

## CVQKD.V035Parallel.Optical.projectedCompression_fullRecord_error

```lean
CVQKD.V035Parallel.Optical.projectedCompression_fullRecord_error.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (n : ℕ)
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  {f g : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} H}
  (hf : MeasureTheory.Integrable.{u_1, 0} f (CVQKD.VirtualSymmetry.recordMeasure n))
  (hg : MeasureTheory.Integrable.{u_1, 0} g (CVQKD.VirtualSymmetry.recordMeasure n)) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      Norm.norm.{u_2}
        (HSub.hSub.{u_2, u_2, u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) (f z))
          ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V)
            (g z))) ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      Norm.norm.{u_1} (HSub.hSub.{u_1, u_1, u_1} (f z) (g z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.projectedCompression_fullRecord_mass

```lean
CVQKD.V035Parallel.Optical.projectedCompression_fullRecord_mass.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (n : ℕ)
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  {f : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{u_1} H}
  (hf : MeasureTheory.Integrable.{u_1, 0} f (CVQKD.VirtualSymmetry.recordMeasure n))
  (hp :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_1} (f z)) :
  LE.le.{0}
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_2}
        ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) (f z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
    (∫ (z : CVQKD.VirtualSymmetry.Records n),
      CVQKD.TraceClass.HermitianTC.realTrace.{u_1} (f z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
```

## CVQKD.V035Parallel.Optical.projectedCompression_marginal_le

```lean
CVQKD.V035Parallel.Optical.projectedCompression_marginal_le.{u_1, u_2, u_4} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] {X : Type u_4} [MeasurableSpace.{u_4} X]
  [TopologicalSpace.SeparableSpace.{u_1} H] [TopologicalSpace.SeparableSpace.{u_2} Q]
  (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H) {μ : MeasureTheory.Measure.{u_4} X}
  {f : X → CVQKD.TraceClass.HermitianTC.{u_1} H} (hf : MeasureTheory.Integrable.{u_1, u_4} f μ)
  (hp : ∀ᵐ (x : X) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_1} (f x)) (r : CVQKD.TraceClass.HermitianTC.{u_1} H)
  (d : ℝ)
  (hd :
    LE.le.{u_1}
      (CVQKD.TraceClass.HermitianTC.operator.{u_1} (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_1} f μ))
      (HSMul.hSMul.{0, u_1, u_1} d (CVQKD.TraceClass.HermitianTC.operator.{u_1} r))) :
  LE.le.{u_2}
    (CVQKD.TraceClass.HermitianTC.operator.{u_2}
      (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, u_2}
        (fun x => (CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) (f x)) μ))
    (HSMul.hSMul.{0, u_2, u_2} d
      (CVQKD.TraceClass.HermitianTC.operator.{u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) r)))
```

## CVQKD.V035Parallel.Optical.projectedCompression_norm_le

```lean
CVQKD.V035Parallel.Optical.projectedCompression_norm_le.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  (T : CVQKD.TraceClass.HermitianTC.{u_1} H) :
  LE.le.{0} (Norm.norm.{u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) T)) (Norm.norm.{u_1} T)
```

## CVQKD.V035Parallel.Optical.projectedCompression_norm_sub_le

```lean
CVQKD.V035Parallel.Optical.projectedCompression_norm_sub_le.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  (T S : CVQKD.TraceClass.HermitianTC.{u_1} H) :
  LE.le.{0}
    (Norm.norm.{u_2}
      (HSub.hSub.{u_2, u_2, u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) T)
        ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) S)))
    (Norm.norm.{u_1} (HSub.hSub.{u_1, u_1, u_1} T S))
```

## CVQKD.V035Parallel.Optical.projectedCompression_positive

```lean
CVQKD.V035Parallel.Optical.projectedCompression_positive.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  {T : CVQKD.TraceClass.HermitianTC.{u_1} H} (hT : CVQKD.TraceClass.HermitianTC.Positive.{u_1} T) :
  CVQKD.TraceClass.HermitianTC.Positive.{u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) T)
```

## CVQKD.V035Parallel.Optical.projectedCompression_trace_le

```lean
CVQKD.V035Parallel.Optical.projectedCompression_trace_le.{u_1, u_2} {H : Type u_1} {Q : Type u_2}
  [NormedAddCommGroup.{u_1} H] [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] [NormedAddCommGroup.{u_2} Q]
  [InnerProductSpace.{0, u_2} ℂ Q] [CompleteSpace.{u_2} Q] (V : LinearIsometry.{0, 0, u_2, u_1} (RingHom.id.{0} ℂ) Q H)
  {T : CVQKD.TraceClass.HermitianTC.{u_1} H} (hT : CVQKD.TraceClass.HermitianTC.Positive.{u_1} T) :
  LE.le.{0}
    (CVQKD.TraceClass.HermitianTC.realTrace.{u_2} ((CVQKD.V035Parallel.Optical.projectedCompression.{u_1, u_2} V) T))
    (CVQKD.TraceClass.HermitianTC.realTrace.{u_1} T)
```

## CVQKD.V035Parallel.Optical.recover_original_joint_records

```lean
CVQKD.V035Parallel.Optical.recover_original_joint_records.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L]
  {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ]
  [TopologicalSpace.SeparableSpace.{u_3} E] [Nontrivial.{u_3} E] (n K : ℕ)
  (A : Set.{0} (CVQKD.VirtualSymmetry.Records n)) (hA : MeasurableSet.{0} A)
  (hAi : CVQKD.VirtualSymmetry.AcceptanceInvariant n A)
  (ρ :
    ↥(CVQKD.TraceClass.TC.{u_3}
        ↥(CVQKD.Purification.EveSpace.{0, u_3} (CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) E)))
  (hρ : ContinuousLinearMap.IsPositive.{0, u_3} ↑ρ)
  (hρs : Eq.{u_3 + 1} (CVQKD.TraceClass.sandwich.{u_3, u_3} (CVQKD.Purification.evePhotonCutoff.{0, u_3} K) ↑ρ) ↑ρ)
  (e0 : E) (he0 : Eq.{1} (Norm.norm.{u_3} e0) 1) {s : L → ℝ} (hs : Measurable.{u_4, 0} s)
  (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{0} (CVQKD.Purification.ABFinite n K)}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, 0} σ μ)
  (hσp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{0} (σ l))
  (hσt : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{0} (σ l)) 1)
  {w : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{0} (CVQKD.Purification.ABFinite n K)}
  (hw : MeasureTheory.Integrable.{0, 0} w (CVQKD.VirtualSymmetry.recordMeasure n))
  (hwp :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{0} (w z))
  (hwm :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{0} (w z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  {ε d : ℝ}
  (hε :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{0}
          (HSub.hSub.{0, 0, 0}
            (CVQKD.VirtualSymmetry.canonicalDensity.{u_3} n K A (CVQKD.TraceClass.HermitianTC.ofPositive.{u_3} ρ hρ) z)
            (w z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      ε)
  (hd :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{0}
        (CVQKD.TraceClass.HermitianTC.operator.{0} (∫ (x : CVQKD.VirtualSymmetry.Outcome n), w (Prod.mk.{0, 0} x y)))
        (HSMul.hSMul.{0, 0, 0} d
          (CVQKD.TraceClass.HermitianTC.operator.{0}
            (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, 0} n s σ μ y)))) :
  have Φ := CVQKD.VirtualSymmetry.physicalRecoveryCLM.{u_3} n K ρ hρ hρs e0 he0;
  CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s
    (fun l => (CVQKD.VirtualSymmetry.discardedMap.{0, 0, u_3} Φ) (σ l))
    (CVQKD.Heterodyne.acceptedDensity.{u_3} n A (CVQKD.TraceClass.HermitianTC.ofPositive.{u_3} ρ hρ))
    (CVQKD.VirtualSymmetry.controlledImage.{0, 0, u_3} n (CVQKD.Purification.fixedEnsemble n K).unitary Φ w) ε d
```

## CVQKD.V035Parallel.Optical.recover_projected_joint_records

```lean
CVQKD.V035Parallel.Optical.recover_projected_joint_records.{u_3, u_4} {E : Type u_3} [NormedAddCommGroup.{u_3} E]
  [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} [MeasurableSpace.{u_4} L]
  {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ]
  [TopologicalSpace.SeparableSpace.{u_3} E] [Nontrivial.{u_3} E] (n K : ℕ)
  (A : Set.{0} (CVQKD.VirtualSymmetry.Records n)) (hA : MeasurableSet.{0} A)
  (hAi : CVQKD.VirtualSymmetry.AcceptanceInvariant n A)
  (ρ :
    ↥(CVQKD.TraceClass.TC.{u_3}
        ↥(CVQKD.Purification.EveSpace.{0, u_3} (CVQKD.Fock.Occupation.{0} (CVQKD.Purification.ABModes n)) E)))
  (hρ : ContinuousLinearMap.IsPositive.{0, u_3} ↑ρ)
  (hρs : Eq.{u_3 + 1} (CVQKD.TraceClass.sandwich.{u_3, u_3} (CVQKD.Purification.evePhotonCutoff.{0, u_3} K) ↑ρ) ↑ρ)
  (e0 : E) (he0 : Eq.{1} (Norm.norm.{u_3} e0) 1) {s : L → ℝ} (hs : Measurable.{u_4, 0} s)
  (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l))
  {σ : L → CVQKD.TraceClass.HermitianTC.{0} ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, 0} σ μ)
  (hσp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{0} (σ l))
  (hσt : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{0} (σ l)) 1)
  {w : CVQKD.VirtualSymmetry.Records n → CVQKD.TraceClass.HermitianTC.{0} ↥(CVQKD.VirtualSymmetry.CanonicalCopy n)}
  (hw : MeasureTheory.Integrable.{0, 0} w (CVQKD.VirtualSymmetry.recordMeasure n))
  (hwp :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{0} (w z))
  (hwm :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{0} (w z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  {ε d : ℝ}
  (hε :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{0}
          (HSub.hSub.{0, 0, 0}
            (CVQKD.Heterodyne.acceptedDensity.{0} n A
              (CVQKD.VirtualSymmetry.canonicalInput.{u_3} n K (CVQKD.TraceClass.HermitianTC.ofPositive.{u_3} ρ hρ)) z)
            (w z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      ε)
  (hd :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{0}
        (CVQKD.TraceClass.HermitianTC.operator.{0}
          (CVQKD.TraceClass.HermitianTC.densityIntegral.{0, 0} (fun x => w (Prod.mk.{0, 0} x y))
            MeasureTheory.MeasureSpace.volume.{0}))
        (HSMul.hSMul.{0, 0, 0} d
          (CVQKD.TraceClass.HermitianTC.operator.{0}
            (CVQKD.TraceClass.HermitianTC.densityIntegral.{u_4, 0}
              (fun l => HSMul.hSMul.{0, 0, 0} (CVQKD.VirtualSymmetry.gaussianDensity n (s l) y) (σ l)) μ)))) :
  have P :=
    CVQKD.V035Parallel.Optical.projectedCompression.{0, 0}
      (CVQKD.Purification.cutoffInclude.{0} (CVQKD.Purification.ABModes n) K);
  have Φ := CVQKD.VirtualSymmetry.physicalRecoveryCLM.{u_3} n K ρ hρ hρs e0 he0;
  CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s
    (fun l => (CVQKD.VirtualSymmetry.discardedMap.{0, 0, u_3} Φ) (P (σ l)))
    (CVQKD.Heterodyne.acceptedDensity.{u_3} n A (CVQKD.TraceClass.HermitianTC.ofPositive.{u_3} ρ hρ))
    (CVQKD.VirtualSymmetry.controlledImage.{0, 0, u_3} n (CVQKD.Purification.fixedEnsemble n K).unitary Φ fun z =>
      P (w z))
    ε d
```

## CVQKD.V035Parallel.Optical.subnormalizedGaussian_finite_properties

```lean
CVQKD.V035Parallel.Optical.subnormalizedGaussian_finite_properties.{u_4, u_5} {L : Type u_4} {I : Type u_5}
  [MeasurableSpace.{u_4} L] {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ]
  [Fintype.{u_5} I] [DecidableEq.{u_5 + 1} I] (n : ℕ) {s : L → ℝ} (hs : Measurable.{u_4, 0} s)
  (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.VirtualSymmetry.FiniteReference.{u_5}}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, u_5} σ μ)
  (hp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_5} (σ l))
  (ht : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_5} (σ l)) 1) :
  MeasureTheory.Integrable.{u_5, 0} (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, u_5} n s σ μ)
      MeasureTheory.MeasureSpace.volume.{0} ∧
    (∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
        CVQKD.TraceClass.HermitianTC.Positive.{u_5}
          (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, u_5} n s σ μ y)) ∧
      LE.le.{0}
        (∫ (y : CVQKD.VirtualSymmetry.Outcome n),
          CVQKD.TraceClass.HermitianTC.realTrace.{u_5}
            (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, u_5} n s σ μ y))
        1
```

## CVQKD.V035Parallel.Optical.subnormalizedGaussian_joint_integrable

```lean
CVQKD.V035Parallel.Optical.subnormalizedGaussian_joint_integrable.{u_1, u_4} {H : Type u_1} [NormedAddCommGroup.{u_1} H]
  [InnerProductSpace.{0, u_1} ℂ H] [CompleteSpace.{u_1} H] {L : Type u_4} [MeasurableSpace.{u_4} L]
  {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ] (n : ℕ) {s : L → ℝ}
  (hs : Measurable.{u_4, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l)) {σ : L → CVQKD.TraceClass.HermitianTC.{u_1} H}
  (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, u_1} σ μ)
  (hp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_1} (σ l))
  (ht : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_1} (σ l)) 1) :
  MeasureTheory.Integrable.{u_1, u_4}
    (fun p => HSMul.hSMul.{0, u_1, u_1} (CVQKD.VirtualSymmetry.gaussianDensity n (s p.1) p.2) (σ p.1))
    (MeasureTheory.Measure.prod.{u_4, 0} μ MeasureTheory.MeasureSpace.volume.{0})
```

## CVQKD.V035Parallel.Optical.subnormalizedGaussian_transport_eq

```lean
CVQKD.V035Parallel.Optical.subnormalizedGaussian_transport_eq.{u_3, u_4, u_5} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} {I : Type u_5}
  [MeasurableSpace.{u_4} L] {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ]
  [Fintype.{u_5} I] [DecidableEq.{u_5 + 1} I] [TopologicalSpace.SeparableSpace.{u_3} E] (n : ℕ) {s : L → ℝ}
  (hs : Measurable.{u_4, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l))
  {σ : L → CVQKD.VirtualSymmetry.FiniteReference.{u_5}} (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, u_5} σ μ)
  (hp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_5} (σ l))
  (ht : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_5} (σ l)) 1)
  (Φ :
    ContinuousLinearMap.{0, 0, u_5, u_3} (RingHom.id.{0} ℝ) CVQKD.VirtualSymmetry.FiniteReference.{u_5}
      (CVQKD.TraceClass.HermitianTC.{u_3} E))
  (hΦ :
    ∀ (T : CVQKD.TraceClass.HermitianTC.{u_5} (EuclideanSpace.{0, u_5} ℂ I)),
      CVQKD.TraceClass.HermitianTC.Positive.{u_5} T → CVQKD.TraceClass.HermitianTC.Positive.{u_3} (Φ T)) :
  ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
    Eq.{u_3 + 1} (CVQKD.VirtualSymmetry.transportedGaussianReference.{u_4, u_5, u_3} n s σ μ Φ y)
      (Φ (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, u_5} n s σ μ y))
```

## CVQKD.V035Parallel.Optical.subnormalized_fullRecord_transport

```lean
CVQKD.V035Parallel.Optical.subnormalized_fullRecord_transport.{u_3, u_4, u_5, u_6} {E : Type u_3}
  [NormedAddCommGroup.{u_3} E] [InnerProductSpace.{0, u_3} ℂ E] [CompleteSpace.{u_3} E] {L : Type u_4} {I : Type u_5}
  [MeasurableSpace.{u_4} L] {μ : MeasureTheory.Measure.{u_4} L} [MeasureTheory.IsProbabilityMeasure.{u_4} μ]
  [Fintype.{u_5} I] [DecidableEq.{u_5 + 1} I] [TopologicalSpace.SeparableSpace.{u_3} E] {J : Type u_6} [Fintype.{u_6} J]
  (n : ℕ) (U : J → ↥(CVQKD.Invariant.ModeUnitary n))
  (Φ :
    ContinuousLinearMap.{0, 0, u_5, max u_3 u_6} (RingHom.id.{0} ℝ) CVQKD.VirtualSymmetry.FiniteReference.{u_5}
      (CVQKD.TraceClass.HermitianTC.{max u_3 u_6} (CVQKD.TraceClass.Blocks.{u_6, u_3} J E)))
  (hΦ :
    ∀ (T : CVQKD.TraceClass.HermitianTC.{u_5} (EuclideanSpace.{0, u_5} ℂ I)),
      CVQKD.TraceClass.HermitianTC.Positive.{u_5} T → CVQKD.TraceClass.HermitianTC.Positive.{max u_3 u_6} (Φ T))
  (hΦt :
    ∀ (T : CVQKD.TraceClass.HermitianTC.{u_5} (EuclideanSpace.{0, u_5} ℂ I)),
      CVQKD.TraceClass.HermitianTC.Positive.{u_5} T →
        Eq.{1} (CVQKD.TraceClass.HermitianTC.realTrace.{max u_3 u_6} (Φ T))
          (CVQKD.TraceClass.HermitianTC.realTrace.{u_5} T))
  (hΦc :
    ∀ (T : CVQKD.VirtualSymmetry.FiniteReference.{u_5}),
      CVQKD.TraceClass.FlagDiagonal.{u_6, u_3} (CVQKD.TraceClass.HermitianTC.toTC.{max u_3 u_6} (Φ T)))
  {s : L → ℝ} (hs : Measurable.{u_4, 0} s) (hs0 : ∀ᵐ (l : L) ∂μ, LT.lt.{0} 0 (s l))
  {σ : L → CVQKD.VirtualSymmetry.FiniteReference.{u_5}} (hσ : MeasureTheory.AEStronglyMeasurable.{u_4, u_5} σ μ)
  (hσp : ∀ᵐ (l : L) ∂μ, CVQKD.TraceClass.HermitianTC.Positive.{u_5} (σ l))
  (hσt : ∀ᵐ (l : L) ∂μ, LE.le.{0} (CVQKD.TraceClass.HermitianTC.realTrace.{u_5} (σ l)) 1)
  {ω w : CVQKD.VirtualSymmetry.Records n → CVQKD.VirtualSymmetry.FiniteReference.{u_5}}
  (hω : MeasureTheory.Integrable.{u_5, 0} ω (CVQKD.VirtualSymmetry.recordMeasure n))
  (hw : MeasureTheory.Integrable.{u_5, 0} w (CVQKD.VirtualSymmetry.recordMeasure n))
  (hwp :
    ∀ᵐ (z : CVQKD.VirtualSymmetry.Records n) ∂CVQKD.VirtualSymmetry.recordMeasure n,
      CVQKD.TraceClass.HermitianTC.Positive.{u_5} (w z))
  (hwm :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        CVQKD.TraceClass.HermitianTC.realTrace.{u_5} (w z) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      1)
  {ε d : ℝ}
  (hε :
    LE.le.{0}
      (∫ (z : CVQKD.VirtualSymmetry.Records n),
        Norm.norm.{u_5} (HSub.hSub.{u_5, u_5, u_5} (ω z) (w z)) ∂CVQKD.VirtualSymmetry.recordMeasure n)
      ε)
  (hd :
    ∀ᵐ (y : CVQKD.VirtualSymmetry.Outcome n),
      LE.le.{u_5}
        (CVQKD.TraceClass.HermitianTC.operator.{u_5} (∫ (x : CVQKD.VirtualSymmetry.Outcome n), w (Prod.mk.{0, 0} x y)))
        (HSMul.hSMul.{0, u_5, u_5} d
          (CVQKD.TraceClass.HermitianTC.operator.{u_5}
            (CVQKD.VirtualSymmetry.finiteGaussianReference.{u_4, u_5} n s σ μ y)))) :
  CVQKD.V035Parallel.Optical.FullRecordProperties.{u_3, u_4} n μ s
    (fun l => (CVQKD.VirtualSymmetry.discardedMap.{u_5, u_6, u_3} Φ) (σ l))
    (CVQKD.VirtualSymmetry.controlledImage.{u_5, u_6, u_3} n U Φ ω)
    (CVQKD.VirtualSymmetry.controlledImage.{u_5, u_6, u_3} n U Φ w) ε d
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_1

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_1.{u_1, u_2, u_3} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  (motive : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → Sort u_3) (val✝ : Unit)
  (h_1 : (val : Unit) → motive (Sum.inl.{0, max u_1 u_2} val))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
  (h_3 :
    (Q : CVQKD.Batched.Batch.{u_1} P) →
      (f : F) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)))) :
  Eq.{u_3}
    (match Sum.inl.{0, max u_1 u_2} val✝ with
    | Sum.inl.{0, max u_1 u_2} val => h_1 ()
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2}) => h_2 Q
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)) => h_3 Q f)
    (h_1 val✝)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_2

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_2.{u_1, u_2, u_3} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  (motive : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → Sort u_3) (Q : CVQKD.Batched.Batch.{u_1} P)
  (h_1 : (val : Unit) → motive (Sum.inl.{0, max u_1 u_2} val))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
  (h_3 :
    (Q : CVQKD.Batched.Batch.{u_1} P) →
      (f : F) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)))) :
  Eq.{u_3}
    (match Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2}) with
    | Sum.inl.{0, max u_1 u_2} val => h_1 ()
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2}) => h_2 Q
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)) => h_3 Q f)
    (h_2 Q)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_3

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.eq_3.{u_1, u_2, u_3} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  (motive : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → Sort u_3) (Q : CVQKD.Batched.Batch.{u_1} P) (f : F)
  (h_1 : (val : Unit) → motive (Sum.inl.{0, max u_1 u_2} val))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
  (h_3 :
    (Q : CVQKD.Batched.Batch.{u_1} P) →
      (f : F) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)))) :
  Eq.{u_3}
    (match Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)) with
    | Sum.inl.{0, max u_1 u_2} val => h_1 ()
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2}) => h_2 Q
    | Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)) => h_3 Q f)
    (h_3 Q f)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.splitter

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.completePublicBlock.match_1.splitter.{u_1, u_2, u_3}
  {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {F : Type u_2}
  (motive : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F → Sort u_3)
  (x✝ : CVQKD.Batched.CompletePublicLabel.{u_1, u_2} P F) (h_1 : (val : Unit) → motive (Sum.inl.{0, max u_1 u_2} val))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q Option.none.{u_2})))
  (h_3 :
    (Q : CVQKD.Batched.Batch.{u_1} P) →
      (f : F) → motive (Sum.inr.{0, max u_1 u_2} (Prod.mk.{u_1, u_2} Q (Option.some.{u_2} f)))) :
  motive x✝
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_1

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_1.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_2}
  (motive : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K → Sort u_4) (val✝ : Unit)
  (h_1 : (val : Unit) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val)))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q)))
  (h_3 : (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) → motive (Sum.inr.{u_1, max (max u_1 u_3) u_2} j)) :
  Eq.{u_4}
    (match Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val✝) with
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val) => h_1 ()
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q) => h_2 Q
    | Sum.inr.{u_1, max (max u_1 u_3) u_2} j => h_3 j)
    (h_1 val✝)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_2

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_2.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_2}
  (motive : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K → Sort u_4) (Q : CVQKD.Batched.Batch.{u_1} P)
  (h_1 : (val : Unit) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val)))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q)))
  (h_3 : (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) → motive (Sum.inr.{u_1, max (max u_1 u_3) u_2} j)) :
  Eq.{u_4}
    (match Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q) with
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val) => h_1 ()
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q) => h_2 Q
    | Sum.inr.{u_1, max (max u_1 u_3) u_2} j => h_3 j)
    (h_2 Q)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_3

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.eq_3.{u_1, u_2, u_3, u_4} {n m r : ℕ}
  {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_2}
  (motive : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K → Sort u_4)
  (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K)
  (h_1 : (val : Unit) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val)))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q)))
  (h_3 : (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) → motive (Sum.inr.{u_1, max (max u_1 u_3) u_2} j)) :
  Eq.{u_4}
    (match Sum.inr.{u_1, max (max u_1 u_3) u_2} j with
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val) => h_1 ()
    | Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q) => h_2 Q
    | Sum.inr.{u_1, max (max u_1 u_3) u_2} j => h_3 j)
    (h_3 j)
```

## _private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.splitter

```lean
_private.CVQKD.Batched.CompleteSemantics.0.CVQKD.Batched.publicTranscript.match_1.splitter.{u_1, u_2, u_3, u_4}
  {n m r : ℕ} {q : CVQKD.Parallel.Reconciliation.Quantization} {V : Type u_1} [Fintype.{u_1} V]
  (P : CVQKD.HolevoScore.KernelProtocol.{u_1} n m r q V) {K : Type u_3} {F : Type u_2}
  (motive : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K → Sort u_4)
  (x✝ : CVQKD.Batched.KeyOutputLabel.{u_1, u_2, u_3} P F K)
  (h_1 : (val : Unit) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inl.{0, u_1} val)))
  (h_2 : (Q : CVQKD.Batched.Batch.{u_1} P) → motive (Sum.inl.{u_1, max (max u_1 u_3) u_2} (Sum.inr.{0, u_1} Q)))
  (h_3 : (j : CVQKD.Batched.AcceptedKeyLabel.{u_1, u_2, u_3} P F K) → motive (Sum.inr.{u_1, max (max u_1 u_3) u_2} j)) :
  motive x✝
```
