import AngleSum.Bent.Split

/-! The rational conditions for the 51 steps from dimension 24 to dimension 75. The row for the step
from n to n+1 is the mixture of `low` and `top` with (n-1) g = 2 f. -/
noncomputable section
namespace FejesToth.Bent
open AllMeasures (mix)

/-- The place of the row for the step from n to n+1 between `low` and `top`. -/
def place (n : ℕ) : ℝ := (((n:ℝ)-1)*(9/110)-9/5)/(((n:ℝ)-1)*(9/110-21/730)+3/10)

theorem place_mem {n : ℕ} (h : 24 ≤ n) (h' : n < 75) : place n ∈ Set.Icc (0:ℝ) 1 := by
  have h1 : (24:ℝ) ≤ n := by exact_mod_cast h
  have h2 : (n:ℝ) ≤ 74 := by exact_mod_cast Nat.le_of_lt_succ h'
  have h3 : 0 < ((n:ℝ)-1)*(9/110-21/730)+3/10 := by linarith
  exact ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).mpr (by linarith)⟩

set_option maxHeartbeats 20000000 in
theorem fits {n : ℕ} (h : 24 ≤ n) (h' : n < 75) : (mixed (place n) low top).Fits n := by
  interval_cases n <;> constructor <;>
    norm_num [Pos3, place, mixed, mix, low, top, o1, o2, o3, AllMeasures.high, AllMeasures.Endpt.A,
      Row.X, Row.β, Row.μ, T, P]

end FejesToth.Bent
