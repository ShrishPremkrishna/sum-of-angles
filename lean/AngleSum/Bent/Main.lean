import AngleSum.Bent.Roots
import AngleSum.Bent.Steps
import AngleSum.Sharp.Measures
import AngleSum.AllMeasures.Main

/-! The bound for all measures in dimensions up to 75: dimensions up to 24 from `AllMeasures`, and from
there one dimension after the other, each with a mixture of the same two rows. -/

namespace FejesToth.Bent
open FejesToth.Angles
open Sharp (WeightedBound AngleBound MeasureBound MeasureAngleBound)

theorem weightedBound : WeightedBound 75 := by
  refine Sharp.climb (a := 24) (by norm_num)
    (fun hd hu he => AllMeasures.bound AllMeasures.slack0 AllMeasures.slack1 hd hu he) fun n h h' => ?_
  exact ⟨_, pivotal _, slack_mixed (low_slack AllMeasures.slack1) top_holds (place_mem h h'),
    split_mixed (place_mem h h') (fits h h')⟩

theorem measureBound : MeasureBound 75 := Sharp.probability_of weightedBound
theorem measureAngleBound : MeasureAngleBound 75 := Sharp.probability_radians_of measureBound
theorem angleBound : AngleBound 75 := Sharp.radians_of weightedBound

/-- The theorem in dimensions up to 38 is a special case. -/
example : MeasureBound 38 := fun hd hu μ hμ => measureBound hd (by omega) μ hμ

end FejesToth.Bent
