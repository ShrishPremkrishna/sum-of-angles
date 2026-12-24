import AngleSum.Sharp.Certified
import AngleSum.Sharp.Cover.Root00
import AngleSum.Sharp.Cover.Root01
import AngleSum.Sharp.Cover.Root10
import AngleSum.Sharp.Cover.Root11
import AngleSum.Sharp.Cover.Root20
import AngleSum.Sharp.Cover.Root21
import AngleSum.Sharp.Cover.Root30
import AngleSum.Sharp.Cover.Root40
import AngleSum.Sharp.Cover.Root41
import AngleSum.Sharp.Cover.Root50
import AngleSum.Sharp.Cover.Root51
import AngleSum.Sharp.Cover.Root60
import AngleSum.Sharp.Cover.Root61

/-! The thirteen checked covers give the inequality of dimension 38 for three lines. -/

namespace FejesToth.Sharp

theorem roots : Roots := by
  intro i hi pos h
  interval_cases i <;> cases pos
  · exact Trial.Sharp.root00
  · exact Trial.Sharp.root01
  · exact Trial.Sharp.root10
  · exact Trial.Sharp.root11
  · exact Trial.Sharp.root20
  · exact Trial.Sharp.root21
  · exact Trial.Sharp.root30
  · exact absurd (h rfl) (by decide)
  · exact Trial.Sharp.root40
  · exact Trial.Sharp.root41
  · exact Trial.Sharp.root50
  · exact Trial.Sharp.root51
  · exact Trial.Sharp.root60
  · exact Trial.Sharp.root61

theorem top_holds : top.Slack := top_slack roots

end FejesToth.Sharp
