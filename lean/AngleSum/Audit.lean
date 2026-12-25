import AngleSum.Main
import AngleSum.Sharp.Main
import AngleSum.Bent.Main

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
example : Bent.Row.Slack Bent.top := Bent.top_holds
example : Sharp.WeightedBound 75 := Bent.weightedBound
example : Sharp.AngleBound 75 := Bent.angleBound
example : Sharp.MeasureBound 75 := Bent.measureBound
example : Sharp.MeasureAngleBound 75 := Bent.measureAngleBound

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
#print Bent.V
#print Bent.U
#print Bent.form
#print Bent.Row.E
#print Bent.Row.W
#print Bent.Row.R
#print Bent.Row.kernel
#print Bent.o1
#print Bent.o2
#print Bent.o3
#print Bent.top
#print Bent.Row.Slack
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
#print axioms Bent.top_holds
#print axioms Bent.weightedBound
#print axioms Bent.angleBound
#print axioms Bent.measureBound
#print axioms Bent.measureAngleBound
