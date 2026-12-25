import AngleSum.Sharp.Roots
import AngleSum.Sharp.Steps
import AngleSum.Sharp.Measures
import AngleSum.AllMeasures.Main

/-! The bound for all measures in dimensions up to 38: dimensions up to 24 from `AllMeasures`, and from
there one dimension after the other, each with a mixture of the same two rows. -/

namespace FejesToth.Sharp
open FejesToth.Angles

theorem weightedBound : WeightedBound 38 := by
  refine climb (a := 24) (by norm_num)
    (fun hd hu he => AllMeasures.bound AllMeasures.slack0 AllMeasures.slack1 hd hu he) fun n h h' => ?_
  exact ⟨_, pivotal _, slack_mixed (low_slack AllMeasures.slack1) top_holds (place_mem h h'),
    ⟨(fits h h').splitting⟩⟩

theorem measureBound : MeasureBound 38 := probability_of weightedBound
theorem measureAngleBound : MeasureAngleBound 38 := probability_radians_of measureBound
theorem angleBound : AngleBound 38 := radians_of weightedBound

/-- The theorem in dimensions up to 24 is a special case. -/
example : MeasureLowBound := fun hd hu μ hμ => measureBound hd (by omega) μ hμ

end FejesToth.Sharp
