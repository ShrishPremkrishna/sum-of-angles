import AngleSum.Bent.Entries
import AngleSum.Bent.Kernel
import AngleSum.Sharp.Positive

/-! Two positive kernels: S0 and B0 stay positive after a quadratic form in q, s, V and in D, G, U is
taken away. The two rational matrices lie just below the inverse Gram matrices of these functions. -/
noncomputable section
namespace FejesToth.Bent
open FejesToth.Angles Real intervalIntegral Set Sharp

/-! The entries as numbers. -/

theorem sym00 : sym 0 0 = 1/6 := by
  change ∫ x in (0:ℝ)..1/2, -2*x*(-2*x) = _
  rw [show (fun x : ℝ => -2*x*(-2*x)) = fun x => 4*x^2 by funext x; ring, integral_const_mul, integral_pow]
  norm_num

theorem sin_half : sin (π*(1/2)) = 1 := by rw [← div_eq_mul_one_div, sin_pi_div_two]
theorem cos_half : cos (π*(1/2)) = 0 := by rw [← div_eq_mul_one_div, cos_pi_div_two]

theorem sym01 : sym 0 1 = 2/π := by
  change ∫ x in (0:ℝ)..1/2, -2*x*(-π*sin (π*x)) = _
  have hp := pi_ne_zero
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => -2*x*cos (π*x)+2/π*sin (π*x)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => -2*x*(-π*sin (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, cos_half]; simp
  · refine (((dlin (-2) x).mul (dcos π x)).add ((dsin π x).const_mul (2/π))).congr_deriv ?_
    field_simp
    ring

theorem sym11 : sym 1 1 = π^2/4 := by
  change ∫ x in (0:ℝ)..1/2, -π*sin (π*x)*(-π*sin (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => π^2/2*x-π/2*(sin (π*x)*cos (π*x))) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => -π*sin (π*x)*(-π*sin (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, cos_half]; simp; ring
  · refine ((dlin (π^2/2) x).sub (((dsin π x).mul (dcos π x)).const_mul (π/2))).congr_deriv ?_
    linear_combination -(π^2/2)*sin_sq_add_cos_sq (π*x)

theorem ant00 : ant 0 0 = 1/2 := by
  change ∫ x in (0:ℝ)..1/2, (1:ℝ)*1 = _
  simp

theorem ant01 : ant 0 1 = 0 := by
  change ∫ x in (0:ℝ)..1/2, 1*(1-π/2*cos (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => x-sin (π*x)/2) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => 1*(1-π/2*cos (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half]; simp
  · exact ((hasDerivAt_id' x).sub ((dsin π x).div_const 2)).congr_deriv (by ring)

theorem sin3_half : sin (3*π*(1/2)) = -1 := by
  rw [show 3*π*(1/2) = π/2+π by ring, sin_add_pi, sin_pi_div_two]

theorem ant02 : ant 0 2 = 0 := by
  change ∫ x in (0:ℝ)..1/2, 1*(3*π*cos (3*π*x)+π*cos (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => sin (3*π*x)+sin (π*x)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => 1*(3*π*cos (3*π*x)+π*cos (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, sin3_half]; simp
  · exact ((dsin (3*π) x).add (dsin π x)).congr_deriv (by ring)

theorem ant11 : ant 1 1 = π^2/16-1/2 := by
  change ∫ x in (0:ℝ)..1/2, (1-π/2*cos (π*x))*(1-π/2*cos (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun x => x-sin (π*x)+(π^2/8*x+π/8*(sin (π*x)*cos (π*x)))) (fun x _ => ?_)
    ((by fun_prop : Continuous fun x : ℝ => (1-π/2*cos (π*x))*(1-π/2*cos (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, cos_half]; simp; ring
  · refine (((hasDerivAt_id' x).sub (dsin π x)).add ((dlin (π^2/8) x).add
      (((dsin π x).mul (dcos π x)).const_mul (π/8)))).congr_deriv ?_
    linear_combination -(π^2/8)*sin_sq_add_cos_sq (π*x)

theorem cos3 (x : ℝ) : cos (3*π*x) = 4*cos (π*x)^3-3*cos (π*x) := by
  rw [mul_assoc 3 π x, cos_three_mul]

theorem ant12 : ant 1 2 = -(π^2/8) := by
  change ∫ x in (0:ℝ)..1/2, (1-π/2*cos (π*x))*(3*π*cos (3*π*x)+π*cos (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => sin (3*π*x)+sin (π*x)-
      (π^2/4*x+π*(sin (π*x)*cos (π*x)/4+3/2*(sin (π*x)*cos (π*x)^3))))
    (fun x _ => ?_) ((by fun_prop : Continuous fun x : ℝ =>
      (1-π/2*cos (π*x))*(3*π*cos (3*π*x)+π*cos (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, cos_half, sin3_half]; simp; ring
  · refine (((dsin (3*π) x).add (dsin π x)).sub ((dlin (π^2/4) x).add
      (((((dsin π x).mul (dcos π x)).div_const 4).add
      (((dsin π x).mul ((dcos π x).pow 3)).const_mul (3/2))).const_mul π))).congr_deriv ?_
    have e : sin (π*x)^2 = 1-cos (π*x)^2 := sin_sq _
    simp only [Pi.pow_apply, cos3, Nat.add_one_sub_one, Nat.cast_ofNat]
    linear_combination (π^2/4+9/2*π^2*cos (π*x)^2)*e

theorem ant22 : ant 2 2 = 5*π^2/2 := by
  change ∫ x in (0:ℝ)..1/2, (3*π*cos (3*π*x)+π*cos (π*x))*(3*π*cos (3*π*x)+π*cos (π*x)) = _
  rw [integral_eq_sub_of_hasDerivAt (f := fun x => 5*π^2*x+
      π*(24*(sin (π*x)*cos (π*x)^5)-18*(sin (π*x)*cos (π*x)^3)+5*(sin (π*x)*cos (π*x))))
    (fun x _ => ?_) ((by fun_prop : Continuous fun x : ℝ =>
      (3*π*cos (3*π*x)+π*cos (π*x))*(3*π*cos (3*π*x)+π*cos (π*x))).intervalIntegrable _ _)]
  · simp only [sin_half, cos_half]; simp; ring
  · refine ((dlin (5*π^2) x).add ((((((dsin π x).mul ((dcos π x).pow 5)).const_mul 24).sub
      (((dsin π x).mul ((dcos π x).pow 3)).const_mul 18)).add
      (((dsin π x).mul (dcos π x)).const_mul 5)).const_mul π)).congr_deriv ?_
    have e : sin (π*x)^2 = 1-cos (π*x)^2 := sin_sq _
    simp only [Pi.pow_apply, cos3, Nat.add_one_sub_one, Nat.cast_ofNat]
    linear_combination (-π^2*(120*cos (π*x)^4-54*cos (π*x)^2+5))*e

end FejesToth.Bent
