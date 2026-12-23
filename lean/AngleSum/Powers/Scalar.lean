import AngleSum.PowerStatements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The scalar inequality y^p ≤ (3/5) y + (2/5) sin² (πy/2) for p ≥ 7/6. Write y = s^6, so that
y^(7/6) = y s. A tangent line bounds s above by a linear function of y. The sine is bounded below by
its cubic Taylor polynomial for y ≤ 3/5, and the cosine of the complement by its quadratic one
for y ≥ 11/20. -/

namespace FejesToth.Angles
open Real

/-- The tangent to the sixth root at c^6. -/
private theorem root_tangent {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    6 * c^5 * s ≤ s^6 + 5 * c^6 := by
  have h := one_add_mul_le_pow (a := s/c - 1) (by linarith [div_nonneg hs hc.le]) 6
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at h
  have h' : (1 + ((6 : ℕ) : ℝ) * (s/c - 1)) * c^6 = 6 * c^5 * s - 5 * c^6 := by
    field_simp
    push_cast
    ring
  linarith

private theorem pi_sq : 2.467 < π^2 / 4 ∧ π^2 / 4 < 2.468 := by
  constructor <;> nlinarith [pi_gt_d4, pi_lt_d4]

private theorem sin_lower {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 3/5) :
    2.467 * y^2 - 2.031 * y^4 ≤ sin (π * y / 2) ^ 2 := by
  obtain ⟨hl, hu⟩ := pi_sq
  set x := π * y / 2 with hx
  have hx0 : 0 < x := by positivity
  have hq : x^2 = π^2 / 4 * y^2 := by rw [hx]; ring
  have hx1 : x ≤ 1 := by nlinarith [pi_lt_d4]
  have hp : 0 ≤ x - x^3/6 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1), pow_pos hx0 2]
  have h := pow_le_pow_left₀ hp (sin_gt_sub_cube hx0).le 2
  have h4 : x^4 = (π^2/4)^2 * y^4 := by rw [hx]; ring
  have h5 : (π^2/4)^2 ≤ 6.092 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_pos h0 4).le
  have h7 := mul_le_mul_of_nonneg_right hl.le (pow_pos h0 2).le
  nlinarith [sq_nonneg (x^3), pow_pos h0 4]

private theorem sin_lower' (y : ℝ) : 1 - 2.468 * (1-y)^2 ≤ sin (π * y / 2) ^ 2 := by
  have h : sin (π * y / 2) = cos (π * (1-y) / 2) := by
    rw [← cos_pi_div_two_sub]
    ring_nf
  rw [h, cos_sq']
  have h' := sin_sq_le_sq (x := π * (1-y) / 2)
  nlinarith [mul_le_mul_of_nonneg_right pi_sq.2.le (sq_nonneg (1-y))]

private theorem root_scalar {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    s^7 < 3/5 * s^6 + 2/5 * sin (π * s^6 / 2) ^ 2 := by
  have hy0 : 0 < s^6 := by positivity
  have hy1 : s^6 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have ha := root_tangent h0.le (show (0:ℝ) < 7/10 by norm_num)
  have hb := root_tangent h0.le (show (0:ℝ) < 17/20 by norm_num)
  have hc := root_tangent h0.le one_pos
  rw [show s^7 = s^6 * s by ring]
  generalize s^6 = y at *
  rcases le_or_gt y (3/5) with h | h
  · have hs := sin_lower hy0 h
    suffices s < 3/5 + 2/5 * (2.467 * y - 2.031 * y^3) by
      nlinarith [mul_lt_mul_of_pos_left this hy0]
    rcases le_or_gt y (1/4) with h' | h'
    · have : y^3 ≤ 1/16 * y := by nlinarith [mul_pos hy0 hy0]
      norm_num at ha
      linarith
    · have : y^3 ≤ 49/100 * y - 0.15*(1 - 5/3*y) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'.le)]
      norm_num at hb
      linarith
  · have hs := sin_lower' y
    have h' : y * s ≤ y * (1 - (1-y)/6) := mul_le_mul_of_nonneg_left (by linarith) hy0.le
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hy1)]

theorem power_scalar : PowerScalar := by
  intro p y hp h0 h1
  have hlt (hy : 0 < y) (hy1 : y < 1) : y ^ p < 3/5 * y + 2/5 * sin (π * y / 2) ^ 2 := by
    have h := root_scalar (s := y ^ (1/6 : ℝ)) (rpow_pos_of_pos hy _)
      (rpow_lt_one hy.le hy1 (by norm_num))
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hy.le, ← rpow_mul hy.le] at h
    norm_num at h
    exact (rpow_le_rpow_of_exponent_ge hy h1 hp).trans_lt h
  refine ⟨?_, hlt⟩
  rcases h0.eq_or_lt with rfl | hy
  · simp [zero_rpow (by linarith : p ≠ 0)]
  · rcases h1.eq_or_lt with rfl | hy1
    · norm_num
    · exact (hlt hy hy1).le

end FejesToth.Angles
