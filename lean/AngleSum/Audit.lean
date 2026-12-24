import AngleSum.Main
import AngleSum.Sharp.Main

open FejesToth FejesToth.Angles

/-! Each theorem has the type given in the statement files. Then everything is printed for `audit.txt`. -/

example : I := three_lines
example : AllMeasures.Slack 0 := AllMeasures.slack0
example : AllMeasures.Slack 1 := AllMeasures.slack1
example : MixedBound := mixedBound
example : MixedEquality := mixedEquality
example : TightBound := tightBound
example : AngleBound := angleBound
example : UniversalBound := universalBound
example : MeasureMixedBound := measureMixedBound
example : MeasureTightBound := measureTightBound
example : MeasureAngleBound := measureAngleBound
example : MeasureUniversalBound := measureUniversalBound
example : PowerScalar := powerScalar
example : PowerBound := powerBound
example : PowerEquality := powerEquality
example : MeasurePowerBound := measurePowerBound
example : MeasurePowerEquality := measurePowerEquality
example : LowBound := lowBound
example : LowAngleBound := lowAngleBound
example : MeasureLowBound := measureLowBound
example : MeasureLowAngleBound := measureLowAngleBound
example : Sharp.Row.Slack Sharp.top := Sharp.top_holds
example : Sharp.WeightedBound 38 := Sharp.weightedBound
example : Sharp.AngleBound 38 := Sharp.angleBound
example : Sharp.MeasureBound 38 := Sharp.measureBound
example : Sharp.MeasureAngleBound 38 := Sharp.measureAngleBound

#print I
#print K
#print Space
#print Sphere
#print Tight
#print Isotropic
#print MixedBound
#print MixedEquality
#print TightBound
#print AngleBound
#print UniversalBound
#print MeasureMixedBound
#print MeasureTightBound
#print MeasureAngleBound
#print MeasureUniversalBound
#print lineAngle
#print SameLine
#print PowerScalar
#print PowerBound
#print PowerEquality
#print MeasurePowerBound
#print MeasurePowerEquality
#print AllMeasures.low
#print AllMeasures.high
#print AllMeasures.kernel
#print AllMeasures.Slack
#print LowBound
#print LowAngleBound
#print MeasureLowBound
#print MeasureLowAngleBound
#print Sharp.Row.kernel
#print Sharp.top
#print Sharp.Row.Slack
#print Sharp.WeightedBound
#print Sharp.AngleBound
#print Sharp.MeasureBound
#print Sharp.MeasureAngleBound
#print axioms three_lines
#print axioms AllMeasures.slack0
#print axioms AllMeasures.slack1
#print axioms mixedBound
#print axioms mixedEquality
#print axioms tightBound
#print axioms angleBound
#print axioms universalBound
#print axioms measureMixedBound
#print axioms measureTightBound
#print axioms measureAngleBound
#print axioms measureUniversalBound
#print axioms powerScalar
#print axioms powerBound
#print axioms powerEquality
#print axioms measurePowerBound
#print axioms measurePowerEquality
#print axioms lowBound
#print axioms lowAngleBound
#print axioms measureLowBound
#print axioms measureLowAngleBound
#print axioms Sharp.top_holds
#print axioms Sharp.weightedBound
#print axioms Sharp.angleBound
#print axioms Sharp.measureBound
#print axioms Sharp.measureAngleBound
