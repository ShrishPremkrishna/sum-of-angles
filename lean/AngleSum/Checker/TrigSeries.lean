import AngleSum.Checker.TaylorFamily
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Enclosure
open Real MeasureTheory Filter Finset Trial
noncomputable section

def integrand (n : ℕ) (x t : ℝ) := t^n * cos (t*x + n*(π/2))

def scD (b : Bool) (n : ℕ) (x : ℝ) :=
  if b then ∫ t in (0:ℝ)..1, integrand n x t else sin (x + n*(π/2))

theorem integrand_le (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ‖integrand n x t‖ ≤ 1 := by
  rw [integrand, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right (pow_nonneg ht.1.le _) (abs_cos_le_one _)).trans
    (pow_le_one₀ ht.1.le ht.2)

theorem scFamily (b : Bool) : Family (scD b) := by
  intro n x
  have e (v : ℝ) : v + (↑(n+1 : ℕ):ℝ)*(π/2) = v + n*(π/2) + π/2 := by
    push_cast
    ring
  change HasDerivAt (fun y => scD b n y) _ x
  cases b
  · simp only [scD, Bool.false_eq_true, ite_false, e, sin_add_pi_div_two]
    simpa using ((hasDerivAt_id' x).add_const (n*(π/2))).sin
  simp only [scD, ite_true, intervalIntegral.integral_of_le zero_le_one]
  have hc (m : ℕ) (y : ℝ) : Continuous (integrand m y) := by unfold integrand; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand n) (F' := integrand (n+1)) (bound := fun _ => 1)
    (univ_mem) (Eventually.of_forall fun y => (hc n y).aestronglyMeasurable)
    (hc n x).integrableOn_Ioc (hc _ _).aestronglyMeasurable ?_
    continuous_const.integrableOn_Ioc ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y _
    exact integrand_le _ _ ht
  · refine Eventually.of_forall fun t y _ => ?_
    unfold integrand
    rw [e, cos_add_pi_div_two]
    convert ((((hasDerivAt_id' y).const_mul t).add_const (n*(π/2))).cos.const_mul (t^n)) using 1
    ring

theorem scBound (b : Bool) (j : ℕ) (x : ℝ) : |scD b j x| ≤ 1 := by
  unfold scD
  split
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := integrand j x) (C := 1)
      (fun t ht => integrand_le _ _ (by simpa [Set.uIoc_of_le zero_le_one] using ht))
    simpa [Real.norm_eq_abs] using h
  · exact abs_sin_le_one _

theorem scValue (b : Bool) (x : ℝ) : scD b 0 x = (if b then Real.sinc x else sin x) := by
  cases b
  · simp [scD]
  simp only [scD, ite_true, integrand, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
  by_cases hx : x = 0
  · simp [hx]
  rw [intervalIntegral.integral_comp_mul_right cos hx, integral_cos, Real.sinc_of_ne_zero hx]
  simp [div_eq_mul_inv, mul_comm]

theorem scOrigin (b : Bool) (j : ℕ) :
    scD b j 0 = if j % 2 == (if b then 0 else 1) then
      (if j % 4 ≥ 2 then (-1:ℝ) else 1) / (if b then (j:ℝ)+1 else 1) else 0 := by
  have e : (j : ℝ)*(π/2) = (j%4 : ℕ)*(π/2) + (j/4 : ℕ)*(2*π) := by
    have h : (j : ℝ) = ↑(j%4 : ℕ) + 4 * (↑(j/4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div j 4).symm
    linear_combination (π/2)*h
  have ee : j%2 = j%4%2 := by omega
  have h3 : cos (3*(π/2)) = 0 ∧ sin (3*(π/2)) = -1 := by
    rw [show 3*(π/2) = π+π/2 by ring, cos_add_pi_div_two, sin_add_pi_div_two]
    simp
  cases b
  · simp only [scD, Bool.false_eq_true, ite_false, zero_add, e, sin_add_nat_mul_two_pi, ee]
    have : j%4 < 4 := Nat.mod_lt _ (by decide)
    generalize j%4 = k at *
    interval_cases k <;> norm_num [show 2*(π/2) = π by ring, h3.2]
  · simp only [scD, ite_true, integrand, mul_zero, zero_add, e, cos_add_nat_mul_two_pi,
      intervalIntegral.integral_mul_const, integral_pow, ee]
    have : j%4 < 4 := Nat.mod_lt _ (by decide)
    generalize j%4 = k at *
    interval_cases k <;> norm_num [show 2*(π/2) = π by ring, h3.1, neg_div]

theorem scSeries (b : Bool) (x u : ℝ) :
    HasSum (fun j => coef (scD b) x j * u^j) (scD b 0 (x+u)) := by
  apply (scFamily b).series x u ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial |u|))
  intro n y
  rw [coef, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  gcongr
  exact mul_le_of_le_one_left (by positivity) (scBound _ _ _)

theorem scMajor (b : Bool) (x q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    |coef (scD b) x (n+5)| * q^(n+5) ≤ q^5/120 * (q/6)^n := by
  have hf : 120 * 6^n ≤ (↑(n+5).factorial : ℝ) := by
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ih =>
      rw [Nat.succ_add, Nat.factorial_succ, Nat.cast_mul, pow_succ, ← mul_assoc, mul_comm _ (6:ℝ)]
      gcongr
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
  rw [coef, abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_pow,
    div_mul_div_comm, pow_add, mul_comm (q^n)]
  apply div_le_div₀ (by positivity) _ (by positivity) hf
  exact mul_le_of_le_one_left (by positivity) (scBound _ _ _)

end
end Enclosure
