import AngleSum.Checker.ChartReal
import Mathlib.Tactic.IntervalCases

/-! The spherical half-angle calculation, with a common positive scale
factored out. No division by the potentially vanishing numerator. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem hpos : 0 < h := half_pos pi_pos

theorem slope_eq {g a b k E N : ℝ} (hg : 0 ≤ g) (hk : 0 < k) (hp : 0 < E+N)
    (hm : 0 ≤ E-N) (ep : E+N = k*b) (em : E-N = k*g^2*a) :
    slope g a b = arcsin (N/E) / h := by
  have hb : 0 < b := pos_of_mul_pos_right (ep ▸ hp : 0 < k*b) hk.le
  have ha : g^2 * √(4*a)^2 = g^2 * (4*a) := by
    by_cases h0 : g = 0
    · simp [h0]
    have hpa := mul_pos hk (sq_pos_of_ne_zero h0)
    rw [sq_sqrt (mul_nonneg (by norm_num) (nonneg_of_mul_nonneg_right
      (em ▸ hm : 0 ≤ k*g^2*a) hpa))]
  let t := g * √(4*a) * (√(4*b))⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have et : t^2 * (E+N) = E-N := by
    unfold t
    rw [mul_pow, mul_pow, inv_pow, ha, sq_sqrt (by positivity : 0 ≤ 4*b), ep, em]
    field_simp
  have he : 0 < E := by linarith
  have ec : cos (2 * arctan t) = N/E := by
    rw [cos_two_mul', cos_sq_arctan, sin_sq_arctan]
    field_simp
    linarith
  have h₁ : -(π / 2) ≤ π / 2 - 2 * arctan t := by linarith [arctan_lt_pi_div_two t]
  have h₂ : π / 2 - 2 * arctan t ≤ π / 2 := by linarith [arctan_nonneg.mpr ht]
  rw [← ec, ← sin_pi_div_two_sub, arcsin_sin h₁ h₂]
  change 1 - 4 / π * arctan t = _ / (π/2)
  have := pi_pos
  field_simp
  ring

theorem half_sum {A B C s d : ℝ} (es : A+B+C = 2*s) (ed : s-A = d) :
    sin B * sin C + (cos A - cos B*cos C) = 2 * sin s * sin d := by
  rw [show sin B * sin C + (cos A - cos B*cos C) = -(cos (B+C)-cos A) by
    rw [cos_add]; ring, cos_sub_cos, show (B+C+A)/2 = s by linarith,
    show (B+C-A)/2 = d by linarith]
  ring

theorem half_diff {A B C s p q : ℝ} (es : A+B+C = 2*s) (ep : s-C = p) (eq : s-B = q) :
    sin B * sin C - (cos A - cos B*cos C) = 2 * sin p * sin q := by
  rw [show sin B * sin C - (cos A - cos B*cos C) = -(cos A-cos (B-C)) by
    rw [cos_sub]; ring, cos_sub_cos, show (A+(B-C))/2 = p by linarith,
    show (A-(B-C))/2 = q by linarith]
  ring

/-- Side lengths A ≥ B ≥ C in radians. The angles s, p, q, d below
are the semiperimeter and its three differences. -/
structure Sides (v : Params) (A B C : ℝ) : Prop where
  perimeter : A+B+C = 2*(h*v.scale*v.s)
  first : h*v.scale*v.s - A = h*v.scale*(v.f*v.g^2*v.H)
  second : h*v.scale*v.s - B = h*v.scale*(v.f*v.Q)
  third : h*v.scale*v.s - C = h*v.scale*v.P

set_option maxHeartbeats 1200000 in
theorem sides {i : ℕ} (hi : i < 7) (x y z : ℝ) :
    let v := params i x y z
    Sides v (h*(1-(if i == 3 then -v.a else v.a))) (h*(1-v.b)) (h*(1-v.c)) := by
  interval_cases i <;> norm_num [params, Params.s] <;> constructor <;>
    simp only [Params.s] <;> ring

theorem sinc_mul (r x : ℝ) : sin (r*x) = r*(x*sinc (r*x)) := by
  rw [← mul_assoc]
  by_cases hr : r*x = 0
  · simp [hr]
  rw [sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]

def sim (A B C : ℝ) := arcsin ((cos A - cos B*cos C)/(sin B*sin C)) / h

theorem angles_local {v : Params} {A B C : ℝ} (e : Sides v A B C)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hp : C < A+B) (hq : B < A+C) (ht : A ≤ B+C)
    (hs : A+B+C < 2*π) (hf : 0 < v.f) (hg : 0 ≤ v.g) (hr : 0 < v.scale) :
    v.toCh.t₀ = sim A B C ∧ v.toCh.t₁ = sim B A C ∧ v.toCh.t₂ = sim C A B ∧
      (0 < v.toCh.p*v.toCh.q-v.toCh.s*v.toCh.H*v.toCh.g^2 → cos A < cos B*cos C) := by
  let r := h*v.scale
  let s := r*v.s
  let p := r*v.P
  let q := r*(v.f*v.Q)
  let d := r*(v.f*v.g^2*v.H)
  let k := 2*r^2*v.f
  let w := v.toCh
  obtain ⟨es, ea, eb, ec⟩ := e
  change A+B+C = 2*s at es
  change s-A = d at ea
  change s-B = q at eb
  change s-C = p at ec
  have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sq : 0 < sin q := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ss : 0 < sin s := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have kp : 0 < k := mul_pos (mul_pos (by norm_num)
    (pow_pos (mul_pos hpos hr) _)) hf
  have ep : sin p = r*w.p := sinc_mul r v.P
  have eq : sin q = r*v.f*w.q := by
    change sin (r*(v.f*v.Q)) = r*v.f*(v.Q*sinc (r*(v.f*v.Q)))
    rw [sinc_mul]; ring
  have ed : sin d = r*v.f*v.g^2*w.H := by
    change sin (r*(v.f*v.g^2*v.H)) = r*v.f*v.g^2*(v.H*sinc (r*(v.f*v.g^2*v.H)))
    rw [sinc_mul]; ring
  have ew : sin s = r*w.s := sinc_mul r v.s
  have e₁ := half_sum es ea
  have e₂ := half_diff es ec eb
  have e₃ := half_sum (show B+A+C = 2*s by linarith) eb
  have e₄ := half_diff (show B+A+C = 2*s by linarith) ec ea
  have e₅ := half_sum (show C+A+B = 2*s by linarith) ec
  have e₆ := half_diff (show C+A+B = 2*s by linarith) eb ea
  have ep₀ : sin B*sin C + -(cos A - cos B*cos C) = k*(w.p*w.q) := by
    rw [← sub_eq_add_neg,e₂,ep,eq]; unfold k; ring
  have em₀ : sin B*sin C - -(cos A - cos B*cos C) = k*v.g^2*(w.s*w.H) := by
    rw [sub_neg_eq_add,e₁,ew,ed]; unfold k; ring
  refine ⟨?_,?_,?_,?_⟩
  · have ha := slope_eq hg kp (by rw [← sub_eq_add_neg,e₂]; positivity)
      (by rw [sub_neg_eq_add,e₁]; positivity) ep₀ em₀
    change -slope v.g (w.s*w.H) (w.p*w.q) = _
    rw [ha, neg_div, arcsin_neg, neg_div, neg_neg]
    rfl
  · apply slope_eq hg kp
    · rw [e₃]; positivity
    · rw [e₄]; positivity
    · rw [e₃,ew,eq]; unfold k; change _ = _ * (w.s*w.q); ring
    · rw [e₄,ep,ed]; unfold k; change _ = _ * (w.p*w.H); ring
  · apply slope_eq (mul_nonneg hf.le hg) (show 0 < 2*r^2 by
      have := mul_pos hpos hr; unfold r; positivity)
    · rw [e₅]; positivity
    · rw [e₆]; positivity
    · rw [e₅,ew,ep]; change _ = _ * (w.s*w.p); ring
    · rw [e₆,eq,ed]; change _ = _ * (w.q*w.H); ring
  · intro hn
    change 0 < w.p*w.q-w.s*w.H*v.g^2 at hn
    linarith only [ep₀, em₀, mul_pos kp hn]

theorem angles {v : Params} {A B C : ℝ} (e : Sides v A B C)
    (hc : 0 < C) (hbc : C ≤ B) (hab : B ≤ A) (ht : A ≤ B+C)
    (hs : A+B+C < 2*π) (hf : 0 < v.f) (hg : 0 ≤ v.g) (hr : 0 < v.scale) :
    v.toCh.t₀ = sim A B C ∧ v.toCh.t₁ = sim B A C ∧ v.toCh.t₂ = sim C A B ∧
      (0 < v.toCh.p*v.toCh.q-v.toCh.s*v.toCh.H*v.toCh.g^2 → cos A < cos B*cos C) := by
  exact angles_local e (by linarith) (by linarith) hc (by linarith) (by linarith) ht hs hf hg hr

end FejesToth.Charts
