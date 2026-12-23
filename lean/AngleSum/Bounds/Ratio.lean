import AngleSum.Bounds.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A supporting line to cos at the rational argument 0.81048 proves
Q(b) ≤ 1.13823 b without locating a transcendental maximum. -/

namespace FejesToth.Angles
open Real

theorem trig_enclosure :
    0.724617 ≤ sin 0.81048 ∧ sin 0.81048 ≤ 0.724619 ∧ cos 0.81048 ≤ 0.689151 := by
  have h : |(0.81048 : ℝ)| ≤ 1 := by norm_num
  have hs := abs_le.mp (abs_sin_sub_sum_range_le h 5)
  have hc := (abs_le.mp (abs_cos_sub_sum_range_le h 5)).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs hc
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cos_tangent {a x : ℝ} (ha : a ∈ Set.Icc 0 (π/2)) (hx : x ∈ Set.Icc 0 (π/2)) :
    cos x + sin a * x ≤ cos a + sin a * a := by
  let F := fun t => cos t + sin a * t
  have hd (t : ℝ) : HasDerivAt F (-sin t + sin a) t := by
    simpa only [mul_one, Pi.add_def, F] using! (hasDerivAt_cos t).add ((hasDerivAt_id' t).const_mul (sin a))
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  rcases le_total x a with h | h
  · have hm : MonotoneOn F (Set.Icc 0 a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun t _ => (hd t).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      linarith [sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ t by linarith [ht.1, pi_pos]) ha.2 ht.2.le]
    exact hm ⟨hx.1,h⟩ ⟨ha.1, le_rfl⟩ h
  · have hm : AntitoneOn F (Set.Icc a (π/2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun t _ => (hd t).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      linarith [sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ a by linarith [ha.1, pi_pos]) ht.2.le ht.1.le]
    exact hm ⟨le_rfl,ha.2⟩ ⟨h,hx.2⟩ h

theorem sin_sq_linear {x : ℝ} (hx : x ∈ Set.Icc 0 (π/2)) :
    sin x ^ 2 ≤ 0.724619 * x := by
  have hpi := pi_gt_d6
  have he : cos (2*x) = 1 - 2 * sin x ^ 2 := by
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq x]
  by_cases h : x ≤ 0.7
  · exact sin_sq_le_sq.trans (by nlinarith [hx.1])
  by_cases h' : 2*x ≤ π/2
  · have hc := cos_nonneg_of_mem_Icc (show 2*x ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith, h'⟩)
    linarith
  have ht := cos_tangent (a := 0.81048) (x := π-2*x) ⟨by norm_num, by linarith⟩
    ⟨by linarith [hx.2], by linarith⟩
  rw [cos_pi_sub, he] at ht
  obtain ⟨hs, hs', hc⟩ := trig_enclosure
  linarith [mul_le_mul_of_nonneg_right hs' hx.1,
    mul_le_mul_of_nonneg_right hpi.le (show 0 ≤ sin 0.81048 by linarith)]

theorem ratio {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : Q b ≤ 1.13823 * b := by
  refine (sin_sq_linear (x := h*b) ⟨mul_nonneg h_pos.le hb.1,
    mul_le_of_le_one_right h_pos.le hb.2⟩).trans ?_
  unfold h
  linarith [mul_le_mul_of_nonneg_right pi_lt_d6.le hb.1, hb.1]

end FejesToth.Angles
