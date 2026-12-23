import AngleSum.Checker.Division
import Mathlib.Analysis.Real.Pi.Bounds

namespace Enclosure
open Trial Real

theorem piHalf_error : |(F : ℝ) * (π/2) - (piHalf : ℝ)| ≤ 1 := by
  rw [show F = 18446744073709551616 by decide,
    show piHalf = 28976077832308491369 by decide]
  norm_num
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem halfPi_model : Models h (const (π/2)) := by
  apply scalar_model
  rw [Nat.cast_one, Int.cast_natCast]
  exact piHalf_error

theorem fourPi_model : Models fourPi (const (4/π)) := by
  apply scalar_model
  rw [show F = 18446744073709551616 by decide, ← mul_div_assoc, abs_le,
    le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ Real.pi_pos, div_le_iff₀ Real.pi_pos]
  norm_num
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

end Enclosure
