import AngleSum.Checker.ChartSoundness
import AngleSum.Bounds.Measures
import AngleSum.Bounds.Equality
import AngleSum.Powers.Measures
import AngleSum.AllMeasures.Main
import AngleSum.Cover.Cover00
import AngleSum.Cover.Cover01
import AngleSum.Cover.Cover10
import AngleSum.Cover.Cover11
import AngleSum.Cover.Cover20
import AngleSum.Cover.Cover21
import AngleSum.Cover.Cover30
import AngleSum.Cover.Cover40
import AngleSum.Cover.Cover41
import AngleSum.Cover.Cover50
import AngleSum.Cover.Cover51
import AngleSum.Cover.Cover60
import AngleSum.Cover.Cover61

/-! The thirteen checked covers give the three-line inequality `I`, and `I` gives every bound in
`AngleSum.Statements` and `AngleSum.PowerStatements`. The bounds in `AngleSum.LowStatements` follow from
the 26 covers in `AngleSum.AllMeasures.Main`. No hypotheses are left. -/

namespace FejesToth

theorem roots : Roots := by
  intro i hi pos h
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases pos
    · exact Trial.cover_0_0_0_0
    · exact Trial.cover_0_1_0_0
  · cases pos
    · exact Trial.cover_1_0_0_0
    · exact Trial.cover_1_1_0_0
  · cases pos
    · exact Trial.cover_2_0_0_0
    · exact Trial.cover_2_1_0_0
  · cases pos
    · exact Trial.cover_3_0_0_0
    · exact absurd (h rfl) (by decide)
  · cases pos
    · exact Trial.cover_4_0_0_0
    · exact Trial.cover_4_1_0_0
  · cases pos
    · exact Trial.cover_5_0_0_0
    · exact Trial.cover_5_1_0_0
  · cases pos
    · exact Trial.cover_6_0_0_0
    · exact Trial.cover_6_1_0_0

theorem three_lines : I := soundness roots

namespace Angles
theorem mixedBound : MixedBound := mixed three_lines
theorem mixedEquality : MixedEquality := mixed_equality three_lines
theorem tightBound : TightBound := tight three_lines
theorem angleBound : AngleBound := angles three_lines
theorem universalBound : UniversalBound := universal three_lines
theorem measureMixedBound : MeasureMixedBound := measure_mixed three_lines
theorem measureTightBound : MeasureTightBound := measure_tight three_lines
theorem measureAngleBound : MeasureAngleBound := measure_angles three_lines
theorem measureUniversalBound : MeasureUniversalBound := measure_universal three_lines
theorem powerScalar : PowerScalar := power_scalar
theorem powerBound : PowerBound := power_bound mixedBound
theorem powerEquality : PowerEquality := power_equality mixedBound
theorem measurePowerBound : MeasurePowerBound := measure_power_bound measureMixedBound
theorem measurePowerEquality : MeasurePowerEquality := measure_power_equality measureMixedBound
theorem lowBound : LowBound := AllMeasures.weighted_of AllMeasures.slack0 AllMeasures.slack1
theorem lowAngleBound : LowAngleBound := AllMeasures.radians_of lowBound
theorem measureLowBound : MeasureLowBound := AllMeasures.probability_of lowBound
theorem measureLowAngleBound : MeasureLowAngleBound := AllMeasures.probability_radians_of measureLowBound
end Angles
end FejesToth
