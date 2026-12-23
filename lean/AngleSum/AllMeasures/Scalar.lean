import AngleSum.LowStatements
import Mathlib.Tactic.Linarith

/-! The scalar input. We interpolate the complete pivot values, including
the odd term, rather than interpolating the two factors in that term. -/
noncomputable section
namespace FejesToth.AllMeasures
open Real

theorem interpolate (h₀ : Slack 0) (h₁ : Slack 1) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Slack s := by
  intro x y z hx hy hz hg
  have h0 := h₀ x y z hx hy hz hg
  have h1 := h₁ x y z hx hy hz hg
  unfold pivot interp mix at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h1 hs.1]

end FejesToth.AllMeasures
