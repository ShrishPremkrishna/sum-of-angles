import AngleSum.ThreeLine
import AngleSum.Checker.CertificateTrial

namespace FejesToth

/-- The thirteen proof obligations emitted by `generate_certificate.py`.
The positive branch of chart 3 is absent. -/
def Roots : Prop :=
  ∀ i : Nat, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) → Trial.Cover i pos 0 0

/-- Soundness of the checker, proved in `AngleSum.Checker.ChartSoundness`. -/
def Soundness : Prop := Roots → I

end FejesToth
