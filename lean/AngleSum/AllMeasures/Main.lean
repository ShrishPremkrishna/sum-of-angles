import AngleSum.AllMeasures.Bounds
import AngleSum.AllMeasures.Soundness
import AngleSum.AllMeasures.Cover.Check000
import AngleSum.AllMeasures.Cover.Check001
import AngleSum.AllMeasures.Cover.Check010
import AngleSum.AllMeasures.Cover.Check011
import AngleSum.AllMeasures.Cover.Check020
import AngleSum.AllMeasures.Cover.Check021
import AngleSum.AllMeasures.Cover.Check030
import AngleSum.AllMeasures.Cover.Check040
import AngleSum.AllMeasures.Cover.Check041
import AngleSum.AllMeasures.Cover.Check050
import AngleSum.AllMeasures.Cover.Check051
import AngleSum.AllMeasures.Cover.Check060
import AngleSum.AllMeasures.Cover.Check061
import AngleSum.AllMeasures.Cover.Check100
import AngleSum.AllMeasures.Cover.Check101
import AngleSum.AllMeasures.Cover.Check110
import AngleSum.AllMeasures.Cover.Check111
import AngleSum.AllMeasures.Cover.Check120
import AngleSum.AllMeasures.Cover.Check121
import AngleSum.AllMeasures.Cover.Check130
import AngleSum.AllMeasures.Cover.Check140
import AngleSum.AllMeasures.Cover.Check141
import AngleSum.AllMeasures.Cover.Check150
import AngleSum.AllMeasures.Cover.Check151
import AngleSum.AllMeasures.Cover.Check160
import AngleSum.AllMeasures.Cover.Check161

/-! The 26 checked covers give the two inequalities for three lines in `AngleSum.LowStatements`. -/

namespace FejesToth.AllMeasures

theorem roots0 : Verify.Roots false := by
  intro i hi pos h
  interval_cases i <;> cases pos
  · exact Trial.AllMeasures.box_000_0_0
  · exact Trial.AllMeasures.box_001_0_0
  · exact Trial.AllMeasures.box_010_0_0
  · exact Trial.AllMeasures.box_011_0_0
  · exact Trial.AllMeasures.box_020_0_0
  · exact Trial.AllMeasures.box_021_0_0
  · exact Trial.AllMeasures.box_030_0_0
  · exact absurd (h rfl) (by decide)
  · exact Trial.AllMeasures.box_040_0_0
  · exact Trial.AllMeasures.box_041_0_0
  · exact Trial.AllMeasures.box_050_0_0
  · exact Trial.AllMeasures.box_051_0_0
  · exact Trial.AllMeasures.box_060_0_0
  · exact Trial.AllMeasures.box_061_0_0

theorem slack0 : Slack 0 := Verify.soundness false roots0

theorem roots1 : Verify.Roots true := by
  intro i hi pos h
  interval_cases i <;> cases pos
  · exact Trial.AllMeasures.box_100_0_0
  · exact Trial.AllMeasures.box_101_0_0
  · exact Trial.AllMeasures.box_110_0_0
  · exact Trial.AllMeasures.box_111_0_0
  · exact Trial.AllMeasures.box_120_0_0
  · exact Trial.AllMeasures.box_121_0_0
  · exact Trial.AllMeasures.box_130_0_0
  · exact absurd (h rfl) (by decide)
  · exact Trial.AllMeasures.box_140_0_0
  · exact Trial.AllMeasures.box_141_0_0
  · exact Trial.AllMeasures.box_150_0_0
  · exact Trial.AllMeasures.box_151_0_0
  · exact Trial.AllMeasures.box_160_0_0
  · exact Trial.AllMeasures.box_161_0_0

theorem slack1 : Slack 1 := Verify.soundness true roots1

end FejesToth.AllMeasures
