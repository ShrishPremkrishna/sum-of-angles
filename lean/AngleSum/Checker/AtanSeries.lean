import AngleSum.Checker.TaylorFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Enclosure
open Trial Real Complex
noncomputable section

def pole (z : ℂ) := (I-z)⁻¹

def atD : ℕ → ℝ → ℝ
  | 0 => Real.arctan
  | n+1 => fun x => n.factorial * (I * pole x ^ (n+1)).re

theorem atFamily : Family atD := by
  intro n x
  cases n with
  | zero =>
    rw [atD, atD]
    simpa [pole, Complex.inv_im, Complex.normSq_apply, pow_two, add_comm, neg_div] using
      Real.hasDerivAt_arctan x
  | succ n =>
    have hn : I-(x:ℂ) ≠ 0 := by
      intro he
      simpa using congrArg Complex.im he
    have hp : HasDerivAt pole (pole x ^ 2) (x:ℂ) := by
      change HasDerivAt (fun z : ℂ => I-z)⁻¹ _ _
      simpa [pole, div_eq_mul_inv] using ((hasDerivAt_id' (x:ℂ)).const_sub I).inv hn
    have he := ((hp.pow (n+1)).const_mul I).real_of_complex.const_mul (n.factorial:ℝ)
    rw [atD, atD]
    convert he using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show I * (((n:ℂ)+1) * pole x ^ n * pole x ^ 2) =
      ((n:ℂ)+1) * (I * pole x ^ (n+1+1)) by ring]
    simp [Complex.mul_re]
    ring

theorem atMajor (n : ℕ) (x : ℝ) : |coef atD x (n+1)| ≤ 1/((n:ℝ)+1) := by
  have hn : ‖pole x‖ ≤ 1 := by
    rw [pole, norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using abs_im_le_norm (I-(x:ℂ)))
  have he := abs_re_le_norm (I * pole x ^ (n+1))
  rw [norm_mul, norm_I, one_mul, norm_pow] at he
  rw [coef, atD, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, abs_div, abs_mul,
    Nat.abs_cast, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0:ℝ) < n+1)]
  have hf : (0:ℝ) < n.factorial := by positivity
  field_simp
  exact he.trans (pow_le_one₀ (norm_nonneg _) hn)

theorem atSeries (x u : ℝ) (hu : |u| < 1) :
    HasSum (fun j => coef atD x j * u^j) (Real.arctan (x+u)) := by
  apply atFamily.series x u ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (abs_nonneg u) hu))
  intro n y
  exact mul_le_of_le_one_left (by positivity) ((atMajor n y).trans
    (div_le_one_of_le₀ (by simp) (by positivity)))

theorem atCoef (x : ℝ) :
    coef atD x 1 = 1/(1+x^2) ∧
    coef atD x 2 = -x/(1+x^2)^2 ∧
    coef atD x 3 = (3*x^2-1)/(3*(1+x^2)^3) ∧
    coef atD x 4 = x*(1-x^2)/(1+x^2)^4 := by
  have h : 0 < x*x+1 := by nlinarith [sq_nonneg x]
  norm_num [coef, atD, Nat.factorial, pole, pow_succ, Complex.mul_im,
    Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  repeat' apply And.intro
  all_goals field_simp; ring

end
end Enclosure
