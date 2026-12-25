import AngleSum.Bent.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The three weights of dimension 75 are nonnegative on [0,1]. All four functions change sign under
b -> 1-b, so bounds for D, G and U on [0,1/2] are enough. -/
noncomputable section
namespace FejesToth.Bent
open Real Sharp

private theorem hpos : 0 < h := by unfold h; positivity

theorem D_flip (b : ℝ) : D (1-b) = -D b := by
  rw [D_cos, D_cos, mul_sub, mul_one, cos_pi_sub]; ring

theorem G_flip (b : ℝ) : G (1-b) = -G b := by
  unfold G
  rw [show 3*(π*(1-b)) = π-3*(π*b)+2*π by ring, cos_add_two_pi, cos_pi_sub,
    show π*(1-b) = π-π*b by ring, cos_pi_sub]
  ring

theorem U_flip (b : ℝ) : U (1-b) = -U b := by
  unfold U V q
  rw [sub_sub_cancel, mul_comm (1-b) b]; ring

theorem D_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/2) : 0 ≤ D e := by
  have := one_sub_mul_le_cos (x := π*e) (by positivity) (by nlinarith [pi_pos])
  rw [show 2/π*(π*e) = 2*e by field_simp] at this
  rw [D_cos]; linarith

theorem D_upper {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : D e ≤ e-e^2 := by
  have := mul_le_sin (x := h*e) (mul_nonneg hpos.le h0) (by unfold h; nlinarith [pi_pos])
  rw [show 2/π*(h*e) = e by unfold h; field_simp] at this
  unfold D Q
  linarith [pow_le_pow_left₀ h0 this 2]

theorem D_lower {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : e-5/2*e^2 ≤ D e := by
  have h2 : sin (h*e)^2 ≤ (h*e)^2 :=
    pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpos.le h0)
      (by unfold h; nlinarith [pi_pos])) (sin_le (mul_nonneg hpos.le h0)) 2
  have h3 : h^2 ≤ 5/2 := by unfold h; nlinarith [pi_pos, pi_lt_d2]
  unfold D Q
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg e)]

theorem G_eq (b : ℝ) : G b = -(4*(cos (π*b)*sin (π*b)^2)) := by
  unfold G; rw [cos_three_mul, sin_sq]; ring

theorem G_nonpos {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/2) : G e ≤ 0 := by
  have : 0 ≤ cos (π*e) := cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  rw [G_eq]; linarith [mul_nonneg this (sq_nonneg (sin (π*e)))]

theorem G_lower (e : ℝ) : -2 ≤ G e := by
  unfold G; linarith [neg_one_le_cos (3*(π*e)), cos_le_one (π*e)]

theorem U_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/2) : 0 ≤ U e := by
  have hq : 0 ≤ q e := mul_nonneg h0 (by linarith)
  unfold U; rw [V_eq ⟨h0, by linarith⟩]
  exact mul_nonneg (by linarith) (by positivity)

theorem U_upper {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/2) : U e ≤ 3/100 := by
  have hq : 0 ≤ q e := mul_nonneg h0 (by linarith)
  have h2 : q e/(q e+309/10000) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have h3 : 0 ≤ q e/(q e+309/10000) := by positivity
  unfold U; rw [V_eq ⟨h0, by linarith⟩]
  nlinarith [mul_nonneg h0 h3]

theorem U_small {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1/2) : U e ≤ (1-2*e)*q e := by
  have hq : 0 ≤ q e := mul_nonneg h0 (by linarith)
  unfold U; rw [V_eq ⟨h0, by linarith⟩]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- A combination is nonnegative on [0,1] if it is on [0,1/2] in both directions. -/
theorem of_halves {l : ℝ → ℝ} (h1 : ∀ e, 0 ≤ e → e ≤ 1/2 → 0 ≤ l e)
    (h2 : ∀ e, 0 ≤ e → e ≤ 1/2 → 0 ≤ l (1-e)) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ l b := by
  rcases le_total b (1/2) with h|h
  · exact h1 b hb.1 h
  · simpa using h2 (1-b) (by linarith [hb.2]) (by linarith)

theorem l1_nonneg {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ l1 b := by
  refine of_halves (fun e h0 h1 => ?_) (fun e h0 h1 => ?_) hb <;> unfold l1
  · linarith [D_nonneg h0 h1, G_lower e, U_upper h0 h1]
  · rw [D_flip, G_flip, U_flip]
    linarith [D_upper h0 (by linarith), sq_nonneg e, G_nonpos h0 h1, U_nonneg h0 h1]

theorem l2_nonneg {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ l2 b := by
  refine of_halves (fun e h0 h1 => ?_) (fun e h0 h1 => ?_) hb <;> unfold l2
  · linarith [D_upper h0 (by linarith), sq_nonneg e, G_lower e, U_upper h0 h1]
  · rw [D_flip, G_flip, U_flip]
    linarith [D_nonneg h0 h1, G_nonpos h0 h1, U_nonneg h0 h1]

theorem l3_nonneg {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ l3 b := by
  refine of_halves (fun e h0 h1 => ?_) (fun e h0 h1 => ?_) hb <;> unfold l3
  · nlinarith [D_upper h0 (by linarith), sq_nonneg (e-1/2), G_lower e, U_nonneg h0 h1]
  · rw [D_flip, G_flip, U_flip]
    have := U_small h0 h1
    unfold q at this
    have h3 : 0 ≤ e*(1/2-e) := mul_nonneg h0 (by linarith)
    nlinarith [D_lower h0 (by linarith), G_nonpos h0 h1, mul_nonneg h3 h0]

end FejesToth.Bent
