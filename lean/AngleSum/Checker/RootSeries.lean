import AngleSum.Checker.Composition
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.FieldSimp

namespace Enclosure
open Trial Real
noncomputable section

theorem binomial_rec (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose a (n+1) = (a - n) * Ring.choose a n := by
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  have h (k : ℕ) : (k.factorial : ℝ) * Ring.choose a k =
      (descPochhammer ℤ k).smeval a := by
    rw [← nsmul_eq_mul, Ring.descPochhammer_eq_factorial_smul_choose]
  rw [← mul_assoc, mul_comm (n.factorial : ℝ), ← Nat.cast_succ, ← Nat.cast_mul,
    ← Nat.factorial_succ, h, mul_left_comm, h, descPochhammer_succ_right]
  simp [Polynomial.smeval_mul, Polynomial.smeval_natCast, mul_comm]

theorem binomial_bound {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) :
    |Ring.choose a n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg abs (binomial_rec a n)
    simp only [abs_mul, abs_of_pos (show 0 < (n : ℝ)+1 by positivity)] at h
    apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ)+1 by positivity)).mp
    rw [h, mul_one]
    have h' : |a - n| ≤ (n : ℝ)+1 := by
      rw [abs_le] at *
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans h'

theorem binomial_sum (a z : ℝ) (hz : |z| < 1) :
    HasSum (fun j : ℕ => Ring.choose a j * z^j) ((1+z)^a) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum
    (y := z) (by simpa [eNorm_eq_nnNorm] using! hz)
  simpa [binomialSeries, mul_comm] using h

def rootCoef (a x : ℝ) (j : ℕ) := x^a * Ring.choose a j / x^j

theorem root_sum (a x z : ℝ) (hx : 0 < x) (hz : |z| < x) :
    HasSum (fun j => rootCoef a x j * z^j) ((x+z)^a) := by
  have h₀ : |z/x| < 1 := by rw [abs_div, abs_of_pos hx, div_lt_one hx]; exact hz
  have h₁ : 0 < 1 + z/x := by linarith [(abs_lt.mp h₀).1]
  have h := (binomial_sum a _ h₀).mul_left (x^a)
  rw [← Real.mul_rpow hx.le h₁.le, mul_add, mul_one, mul_div_cancel₀ _ hx.ne'] at h
  refine h.congr_fun fun j => ?_
  unfold rootCoef
  rw [div_pow]
  ring

theorem root_remainder {u : Fn} {a x q : ℝ}
    (ha : |a| ≤ 1) (hu : Bound u q) (hlt : q < x) :
    Bound ((fun p => (x + u p)^a) - horner u (rootCoef a x))
      (x^a * (q/x)^5 * (1-q/x)⁻¹) := by
  have hx := hu.1.trans_lt hlt
  refine majorant hu (div_nonneg hu.1 hx.le) ((div_lt_one hx).mpr hlt)
    (fun p hp => root_sum a x _ hx ((hu.pointwise hp).trans_lt hlt)) ?_
  intro n
  unfold rootCoef
  rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx a), abs_of_pos (pow_pos hx _)]
  have hq := hu.1
  calc
    _ ≤ x^a * 1 / x^(n+5) * q^(n+5) := by gcongr; exact binomial_bound ha _
    _ = _ := by rw [mul_one, div_mul_eq_mul_div, mul_div_assoc, ← div_pow, pow_add]; ring

end
end Enclosure
