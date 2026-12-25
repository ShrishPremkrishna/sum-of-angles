import AngleSum.Bent.Certified
import AngleSum.Bent.Cover.Root00
import AngleSum.Bent.Cover.Root01
import AngleSum.Bent.Cover.Root10
import AngleSum.Bent.Cover.Root11
import AngleSum.Bent.Cover.Root20
import AngleSum.Bent.Cover.Root21
import AngleSum.Bent.Cover.Root30
import AngleSum.Bent.Cover.Root40
import AngleSum.Bent.Cover.Root41
import AngleSum.Bent.Cover.Root50
import AngleSum.Bent.Cover.Root51
import AngleSum.Bent.Cover.Root60
import AngleSum.Bent.Cover.Root61

/-! The thirteen checked covers give the inequality of dimension 75 for three lines. -/

namespace FejesToth.Bent

theorem roots : Roots := by
  intro i hi pos h
  interval_cases i <;> cases pos
  · exact Trial.Bent.root00
  · exact Trial.Bent.root01
  · exact Trial.Bent.root10
  · exact Trial.Bent.root11
  · exact Trial.Bent.root20
  · exact Trial.Bent.root21
  · exact Trial.Bent.root30
  · exact absurd (h rfl) (by decide)
  · exact Trial.Bent.root40
  · exact Trial.Bent.root41
  · exact Trial.Bent.root50
  · exact Trial.Bent.root51
  · exact Trial.Bent.root60
  · exact Trial.Bent.root61

theorem top_holds : top.Slack := top_slack roots

end FejesToth.Bent
