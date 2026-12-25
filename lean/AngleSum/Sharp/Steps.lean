import AngleSum.Sharp.Split

/-! The rational conditions for the fourteen steps from dimension 24 to dimension 38. The row for the
step from n to n+1 is the mixture of `low` and `top` with (n-1) g = 2 f. -/
noncomputable section
namespace FejesToth.Sharp
open AllMeasures (mix)

/-- The place of the row for the step from n to n+1 between `low` and `top`. -/
def place (n : ℕ) : ℝ := (((n:ℝ)-1)*(9/110)-9/5)/(((n:ℝ)-1)*(9/110-43/900)-2/25)

theorem place_mem {n : ℕ} (h : 24 ≤ n) (h' : n < 38) : place n ∈ Set.Icc (0:ℝ) 1 := by
  interval_cases n <;> norm_num [place]

set_option maxHeartbeats 8000000 in
theorem fits {n : ℕ} (h : 24 ≤ n) (h' : n < 38) :
    (mixed (place n) low top).Fits n (place n*(441617/10^6)) := by
  interval_cases n <;> constructor <;>
    norm_num [place, mixed, mix, low, top, AllMeasures.high, AllMeasures.Endpt.A, Row.X, Row.β, T0, T1]

end FejesToth.Sharp
