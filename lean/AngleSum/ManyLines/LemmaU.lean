import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The elementary inequality behind the smoothing step (Lemma U of the notes), multiplied by sin t
so that no cotangent occurs. -/

namespace FejesToth.ManyLines
open Real Set

/-- The derivative has the sign of (π/2 - 1) - sin² 2φ, so the function lies above the smaller of
its two end values, and both are 0. -/
theorem g_nonneg {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 4) :
    2 * φ ≤ sin (2 * φ) + (π / 2 - 1) * tan φ := by
  have hpi := pi_pos
  have hc {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let g := fun t : ℝ => sin (2 * t) + (π / 2 - 1) * tan t - 2 * t
  have hd {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) :
      HasDerivAt g (((π / 2 - 1) - sin (2 * t) ^ 2) / cos t ^ 2) t := by
    have hh := ((((hasDerivAt_id t).const_mul 2).sin).add
      ((hasDerivAt_tan (hc ht).ne').const_mul (π / 2 - 1))).sub ((hasDerivAt_id t).const_mul 2)
    refine hh.congr_deriv ?_
    have := (hc ht).ne'
    simp only [id]
    rw [sin_two_mul, cos_two_mul]
    field_simp
    rw [sin_sq]
    ring
  have hs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) :
      sin (2 * a) ^ 2 ≤ sin (2 * b) ^ 2 :=
    pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)) 2
  suffices 0 ≤ g φ by simp only [g] at this; linarith
  rcases le_total (sin (2 * φ) ^ 2) (π / 2 - 1) with h | h
  · have hm : MonotoneOn g (Icc 0 φ) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hd ⟨ht.1, ht.2.trans h1⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hd ?_).hasDerivWithinAt) (fun t ht => ?_)
      · rw [interior_Icc] at ht; exact ⟨ht.1.le, ht.2.le.trans h1⟩
      · rw [interior_Icc] at ht
        exact div_nonneg (by linarith [hs ht.1.le ht.2.le h1]) (sq_nonneg _)
    have := hm (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0
    simpa [g] using this
  · have hm : AntitoneOn g (Icc φ (π / 4)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun t ht => (hd ⟨h0.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hd ?_).hasDerivWithinAt) (fun t ht => ?_)
      · rw [interior_Icc] at ht; exact ⟨h0.trans ht.1.le, ht.2.le⟩
      · rw [interior_Icc] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs h0 ht.1.le ht.2.le]) (sq_nonneg _)
    have := hm (left_mem_Icc.mpr h1) (right_mem_Icc.mpr h1) h1
    have he : g (π / 4) = 0 := by
      simp only [g, tan_pi_div_four, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]
      ring
    rwa [he] at this

/-- t cot t is decreasing. -/
theorem t_cot_antitone {t τ : ℝ} (h0 : 0 < t) (h1 : t ≤ τ) (h2 : τ < π) :
    τ * cos τ * sin t ≤ t * cos t * sin τ := by
  have hs {s : ℝ} (hs : s ∈ Icc t τ) : 0 < sin s :=
    sin_pos_of_pos_of_lt_pi (h0.trans_le hs.1) (hs.2.trans_lt h2)
  have hd {s : ℝ} (hm : s ∈ Icc t τ) :
      HasDerivAt (fun s => s * cos s / sin s) ((sin (2 * s) / 2 - s) / sin s ^ 2) s := by
    refine (((hasDerivAt_id s).mul (hasDerivAt_cos s)).div (hasDerivAt_sin s)
      (hs hm).ne').congr_deriv ?_
    congr 1
    simp only [Pi.mul_apply, id]
    rw [sin_two_mul]
    linear_combination (-s) * sin_sq_add_cos_sq s
  have hm : AntitoneOn (fun s => s * cos s / sin s) (Icc t τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hd hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
    have h := (interior_subset hs).1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.sin_le (by linarith : 0 ≤ 2 * s)])
      (sq_nonneg _)
  have := hm (left_mem_Icc.mpr h1) (right_mem_Icc.mpr h1) h1
  rwa [div_le_div_iff₀ (hs (right_mem_Icc.mpr h1)) (hs (left_mem_Icc.mpr h1))] at this

/-- The case x = 0, t = τ, which is `g_nonneg` at φ = π/4 - τ. -/
theorem lemmaU_one {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ π / 4) :
    0 ≤ τ * cos τ ^ 2 + cos τ * sin τ * cos (2 * τ) - (π / 2 - 2 * τ) * cos τ * sin τ -
      (π / 2 - τ) * sin τ ^ 2 := by
  have hg := g_nonneg (φ := π / 4 - τ) (by linarith) (by linarith)
  have hc : 0 < cos (π / 4 - τ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg (cos (π / 4 - τ)))
  have ht : cos (π / 4 - τ) ^ 2 * tan (π / 4 - τ) = cos (2 * τ) / 2 := by
    rw [tan_eq_sin_div_cos, show 2 * τ = π / 2 - 2 * (π / 4 - τ) by ring, cos_pi_div_two_sub,
      sin_two_mul]
    field_simp
  have hq : cos (π / 4 - τ) ^ 2 = (1 + sin (2 * τ)) / 2 := by
    rw [cos_sq, show 2 * (π / 4 - τ) = π / 2 - 2 * τ by ring, cos_pi_div_two_sub]
    ring
  have hs : sin (2 * (π / 4 - τ)) = cos (2 * τ) := by
    rw [show 2 * (π / 4 - τ) = π / 2 - 2 * τ by ring, sin_pi_div_two_sub]
  rw [mul_add, mul_left_comm (cos (π / 4 - τ) ^ 2) (π / 2 - 1), ht, hs, hq] at hm
  have h2 := cos_two_mul τ
  have h3 := sin_two_mul τ
  have h4 := sin_sq_add_cos_sq τ
  have h5 : cos τ ^ 2 = (1 + cos (2 * τ)) / 2 := by linarith
  have h6 : sin τ ^ 2 = (1 - cos (2 * τ)) / 2 := by linarith
  have h7 : cos τ * sin τ = sin (2 * τ) / 2 := by linarith
  rw [mul_assoc (π / 2 - 2 * τ), h5, h6, h7]
  linarith

theorem lemmaU {x τ t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (h : t ≤ τ) (hS : x + 2 * τ < π / 2) :
    0 ≤ t * cos t * cos τ + sin t * cos τ * (cos (2 * t) + sin x) / (1 + sin x) -
      (π / 2 - 2 * τ) * sin t * cos t - (π / 2 - x - τ) * sin τ * sin t := by
  have hpi := pi_pos
  have hp : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hsτ : 0 < sin τ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hct : cos τ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith) h
  have hc4 : √2 / 2 ≤ cos τ := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcτ : 0 < cos τ := lt_of_lt_of_le (by positivity) hc4
  -- x = 0 is the worst case
  have h1 : cos (2 * t) ≤ (cos (2 * t) + sin x) / (1 + sin x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [cos_le_one (2 * t)]
  -- t = τ is the worst case
  have h2 : cos τ * cos (2 * τ) - (π / 2 - 2 * τ) * cos τ ≤
      cos τ * cos (2 * t) - (π / 2 - 2 * τ) * cos t := by
    have hsq : 1 / 2 ≤ cos τ * cos τ := by
      have := mul_le_mul hc4 hc4 (by positivity) hcτ.le
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hb : 0 ≤ 2 * cos τ * (cos t + cos τ) - (π / 2 - 2 * τ) := by
      nlinarith [pi_le_four]
    have := mul_nonneg (sub_nonneg.mpr hct) hb
    rw [cos_two_mul τ, cos_two_mul t]
    linarith
  have h3 := t_cot_antitone ht h (by linarith)
  have h4 := lemmaU_one (τ := τ) (by linarith) (by linarith)
  have h5 : cos τ * cos (2 * t) - (π / 2 - 2 * τ) * cos t - (π / 2 - τ) * sin τ ≤
      cos τ * ((cos (2 * t) + sin x) / (1 + sin x)) - (π / 2 - 2 * τ) * cos t -
        (π / 2 - x - τ) * sin τ := by
    have := mul_le_mul_of_nonneg_left h1 hcτ.le
    have := mul_nonneg hx hsτ.le
    linarith
  refine nonneg_of_mul_nonneg_right (a := sin τ) ?_ hsτ
  have e1 := mul_le_mul_of_nonneg_right h3 hcτ.le
  have e2 := mul_le_mul_of_nonneg_left h2 (mul_pos hst hsτ).le
  have e3 := mul_le_mul_of_nonneg_left h5 (mul_pos hst hsτ).le
  have e4 := mul_nonneg hst.le h4
  rw [mul_div_assoc]
  linarith

end FejesToth.ManyLines
