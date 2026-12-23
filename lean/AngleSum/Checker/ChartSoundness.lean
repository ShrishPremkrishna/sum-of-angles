import AngleSum.Checker.ChartMasks
import AngleSum.Checker.Faces

/-! Soundness of the finite arithmetic checker for the signed three-line
inequality. The only input is the thirteen root proofs. -/
namespace FejesToth

theorem soundness : Soundness :=
  Charts.soundness_of Enclosure.passes_rule Charts.cancellations

end FejesToth
