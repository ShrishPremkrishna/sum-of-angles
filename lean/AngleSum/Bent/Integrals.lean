import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Bounds for the integrals of the bent function v against cosine and sine on [0,1/2]. Cosine and
sine are replaced by Taylor polynomials; the moments of 1/w then depend on log (103/3) only. -/
noncomputable section
namespace FejesToth.Bent
open Real intervalIntegral Set
open Finset (range sum_range_succ sum_mul mul_sum sum_congr)

/-! Taylor polynomials. -/

def Cos (n : ℕ) (y : ℝ) := ∑ j ∈ range n, (-1)^j*y^(2*j)/(2*j).factorial
def Sin (n : ℕ) (y : ℝ) := ∑ j ∈ range n, (-1)^j*y^(2*j+1)/(2*j+1).factorial

theorem taylor (n : ℕ) (y : ℝ) : ∑ m ∈ range (2*n), ((y:ℂ)*Complex.I)^m/m.factorial =
    (Cos n y : ℂ) + (Sin n y : ℂ)*Complex.I := by
  induction n with
  | zero => simp [Cos, Sin]
  | succ n ih =>
    have e : (Complex.I)^(2*n) = (-1)^n := by rw [pow_mul, Complex.I_sq]
    rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    unfold Cos Sin
    rw [sum_range_succ, sum_range_succ, mul_pow, mul_pow, pow_succ Complex.I, e]
    push_cast
    ring

theorem trig_bound {n : ℕ} {y : ℝ} (h : |y| ≤ n) :
    |cos y - Cos n y| ≤ |y|^(2*n)/(2*n).factorial*2 ∧ |sin y - Sin n y| ≤ |y|^(2*n)/(2*n).factorial*2 := by
  have hn : ‖(y:ℂ)*Complex.I‖ = |y| := by simp
  have hb := Complex.exp_bound' (x := (y:ℂ)*Complex.I) (n := 2*n) (by
    rw [hn, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [taylor, hn, Complex.exp_mul_I] at hb
  have e : Complex.cos y+Complex.sin y*Complex.I-(Cos n y+Sin n y*Complex.I) =
      ((cos y-Cos n y : ℝ) : ℂ)+((sin y-Sin n y : ℝ) : ℂ)*Complex.I := by
    push_cast; ring
  rw [e] at hb
  constructor
  · refine le_trans ?_ hb
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero] using Complex.abs_re_le_norm (((cos y-Cos n y : ℝ) : ℂ)+((sin y-Sin n y : ℝ) : ℂ)*Complex.I)
  · refine le_trans ?_ hb
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] using Complex.abs_im_le_norm (((cos y-Cos n y : ℝ) : ℂ)+((sin y-Sin n y : ℝ) : ℂ)*Complex.I)

/-- A rational number near π. -/
def p : ℝ := 314159265359/10^11

theorem p_close : |π-p| ≤ 1/10^12 := by
  unfold p
  rw [abs_le]
  constructor <;> linarith [pi_gt_d20, pi_lt_d20]

theorem cos_close {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : |cos (π*x) - Cos 9 (p*x)| ≤ 1/10^11 := by
  have h0 : 0 ≤ p*x := mul_nonneg (by norm_num [p]) hx.1
  have h1 : p*x ≤ 8/5 := by unfold p; linarith [hx.2]
  have h := (trig_bound (n := 9) (y := p*x) (by rw [abs_of_nonneg h0]; norm_num; linarith)).1
  have h2 : |p*x|^(2*9)/(2*9).factorial*2 ≤ 4/10^12 := by
    rw [abs_of_nonneg h0]
    calc (p*x)^(2*9)/(2*9).factorial*2 ≤ (8/5)^(2*9)/(2*9).factorial*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have h3 := (abs_cos_sub_cos_le (π*x) (p*x)).trans_eq (by rw [← sub_mul, abs_mul])
  have h4 : |π-p| * |x| ≤ 1/10^12*1 := mul_le_mul p_close (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
    (abs_nonneg _) (by norm_num)
  have h5 := abs_sub_le (cos (π*x)) (cos (p*x)) (Cos 9 (p*x))
  linarith

theorem sin_close {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : |sin (π*x) - Sin 9 (p*x)| ≤ 1/10^11 := by
  have h0 : 0 ≤ p*x := mul_nonneg (by norm_num [p]) hx.1
  have h1 : p*x ≤ 8/5 := by unfold p; linarith [hx.2]
  have h := (trig_bound (n := 9) (y := p*x) (by rw [abs_of_nonneg h0]; norm_num; linarith)).2
  have h2 : |p*x|^(2*9)/(2*9).factorial*2 ≤ 4/10^12 := by
    rw [abs_of_nonneg h0]
    calc (p*x)^(2*9)/(2*9).factorial*2 ≤ (8/5)^(2*9)/(2*9).factorial*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have h3 := (abs_sin_sub_sin_le (π*x) (p*x)).trans_eq (by rw [← sub_mul, abs_mul])
  have h4 : |π-p| * |x| ≤ 1/10^12*1 := mul_le_mul p_close (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
    (abs_nonneg _) (by norm_num)
  have h5 := abs_sub_le (sin (π*x)) (sin (p*x)) (Sin 9 (p*x))
  linarith

theorem sin3_close {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |sin (3*π*x) - Sin 15 (3*p*x)| ≤ 1/10^11 := by
  have h0 : 0 ≤ 3*p*x := mul_nonneg (by norm_num [p]) hx.1
  have h1 : 3*p*x ≤ 19/4 := by unfold p; linarith [hx.2]
  have h := (trig_bound (n := 15) (y := 3*p*x) (by rw [abs_of_nonneg h0]; norm_num; linarith)).2
  have h2 : |3*p*x|^(2*15)/(2*15).factorial*2 ≤ 4/10^12 := by
    rw [abs_of_nonneg h0]
    calc (3*p*x)^(2*15)/(2*15).factorial*2 ≤ (19/4)^(2*15)/(2*15).factorial*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have h3 := (abs_sin_sub_sin_le (3*π*x) (3*p*x)).trans_eq
    (by rw [show 3*π*x-3*p*x = 3*((π-p)*x) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)])
  have h4 : |π-p| * |x| ≤ 1/10^12*1 := mul_le_mul p_close (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
    (abs_nonneg _) (by norm_num)
  have h5 := abs_sub_le (sin (3*π*x)) (sin (3*p*x)) (Sin 15 (3*p*x))
  linarith

/-! The function v and its moments. x is the distance from 1/2. -/

def w (x : ℝ) := 2809/10000-x^2
def v (x : ℝ) := 3/100*(1-309/10000/w x)

theorem w_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : 309/10000 ≤ w x := by
  unfold w; nlinarith [hx.1, hx.2]

theorem uIcc_half : uIcc (0:ℝ) (1/2) = Icc 0 (1/2) := uIcc_of_le (by norm_num)

theorem v_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : 0 ≤ v x ∧ v x ≤ 3/100 := by
  have hw := w_pos hx
  have h1 : 309/10000/w x ≤ 1 := (div_le_one (by linarith)).mpr hw
  have h2 : 0 ≤ 309/10000/w x := div_nonneg (by norm_num) (by linarith)
  unfold v
  constructor <;> linarith

theorem w_cont : ContinuousOn (fun x => (w x)⁻¹) (Icc (0:ℝ) (1/2)) := by
  have h : Continuous w := by unfold w; fun_prop
  exact h.continuousOn.inv₀ fun x hx => (lt_of_lt_of_le (by norm_num) (w_pos hx)).ne'

theorem v_cont : ContinuousOn v (Icc (0:ℝ) (1/2)) := by
  unfold v
  simp only [div_eq_mul_inv _ (w _)]
  exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul w_cont))

theorem integrable {f : ℝ → ℝ} (h : ContinuousOn f (Icc (0:ℝ) (1/2))) :
    IntervalIntegrable f MeasureTheory.volume 0 (1/2) :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_half])

def L : ℝ := log (103/3)

/-- The moments of 1/w as numbers. -/
def mom : ℕ → ℝ
  | 0 => L/(53/50)
  | j+1 => 2809/10000*mom j - (1/2)^(2*j+1)/(2*j+1)

theorem log_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun x => log (53/100+x)-log (53/100-x)) (53/50*(w x)⁻¹) x := by
  have h1 : (53/100+x) ≠ 0 := by linarith [hx.1]
  have h2 : (53/100-x) ≠ 0 := by linarith [hx.2]
  have h3 : w x = (53/100+x)*(53/100-x) := by unfold w; ring
  refine ((((hasDerivAt_id' x).const_add (53/100)).log h1).sub
    (((hasDerivAt_id' x).const_sub (53/100)).log h2)).congr_deriv ?_
  rw [h3, show (53/50:ℝ) = (53/100+x)+(53/100-x) by ring]
  generalize 53/100+x = a at *
  generalize 53/100-x = b at *
  field_simp
  ring

theorem L_eq : log (53/100+1/2)-log (53/100-1/2) = L := by
  rw [← log_div (by norm_num) (by norm_num), L]; norm_num

theorem moment (j : ℕ) : ∫ x in (0:ℝ)..1/2, x^(2*j)*(w x)⁻¹ = mom j := by
  induction j with
  | zero =>
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1/2) (fun x hx => log_deriv (uIcc_half ▸ hx))
      (integrable (continuousOn_const.mul w_cont))
    rw [integral_const_mul, L_eq] at h
    simp only [add_zero, sub_zero, sub_self] at h
    simp only [mul_zero, pow_zero, one_mul, mom]
    linarith
  | succ j ih =>
    have e : ∫ x in (0:ℝ)..1/2, x^(2*(j+1))*(w x)⁻¹ =
        ∫ x in (0:ℝ)..1/2, (2809/10000*(x^(2*j)*(w x)⁻¹) - x^(2*j)) := by
      refine integral_congr fun x hx => ?_
      have := w_pos (uIcc_half ▸ hx)
      have h : w x ≠ 0 := by linarith
      field_simp
      unfold w
      ring
    have c1 : ContinuousOn (fun x => 2809/10000*(x^(2*j)*(w x)⁻¹)) (Icc (0:ℝ) (1/2)) :=
      continuousOn_const.mul ((continuousOn_pow _).mul w_cont)
    have c2 : ContinuousOn (fun x : ℝ => x^(2*j)) (Icc (0:ℝ) (1/2)) := continuousOn_pow _
    rw [e, integral_sub (integrable c1) (integrable c2), integral_const_mul, ih, integral_pow]
    simp [mom]

/-- The moments of v as numbers. -/
def vom (j : ℕ) : ℝ := 3/100*((1/2)^(2*j+1)/(2*j+1) - 309/10000*mom j)

theorem v_moment (j : ℕ) : ∫ x in (0:ℝ)..1/2, x^(2*j)*v x = vom j := by
  have e : ∫ x in (0:ℝ)..1/2, x^(2*j)*v x =
      ∫ x in (0:ℝ)..1/2, (3/100*x^(2*j) - 3/100*(309/10000)*(x^(2*j)*(w x)⁻¹)) := by
    refine integral_congr fun x _ => ?_
    simp only [v]
    ring
  have c1 : ContinuousOn (fun x : ℝ => 3/100*x^(2*j)) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (continuousOn_pow _)
  have c2 : ContinuousOn (fun x => 3/100*(309/10000)*(x^(2*j)*(w x)⁻¹)) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul ((continuousOn_pow _).mul w_cont)
  rw [e, integral_sub (integrable c1) (integrable c2), integral_const_mul,
    integral_const_mul, moment, integral_pow, vom]
  simp
  ring

theorem moment_sum (n : ℕ) (c : ℕ → ℝ) (k : ℕ → ℕ) :
    ∫ x in (0:ℝ)..1/2, (∑ j ∈ range n, c j*x^(2*k j))*v x = ∑ j ∈ range n, c j*vom (k j) := by
  simp only [sum_mul, mul_assoc]
  have c (j : ℕ) : ContinuousOn (fun x => c j*(x^(2*k j)*v x)) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul ((continuousOn_pow _).mul v_cont)
  rw [integral_finsetSum fun j _ => integrable (c j)]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul, v_moment]

theorem close {f g : ℝ → ℝ} {ε : ℝ} (hf : ContinuousOn f (Icc (0:ℝ) (1/2)))
    (hg : ContinuousOn g (Icc (0:ℝ) (1/2))) (h : ∀ x ∈ Icc (0:ℝ) (1/2), |f x-g x| ≤ ε) :
    |(∫ x in (0:ℝ)..1/2, f x*v x) - ∫ x in (0:ℝ)..1/2, g x*v x| ≤ ε*(3/100)*(1/2) := by
  have c1 : ContinuousOn (fun x => f x*v x) (Icc (0:ℝ) (1/2)) := hf.mul v_cont
  have c2 : ContinuousOn (fun x => g x*v x) (Icc (0:ℝ) (1/2)) := hg.mul v_cont
  rw [← integral_sub (integrable c1) (integrable c2)]
  have hh := norm_integral_le_of_norm_le_const (a := 0) (b := 1/2) (C := ε*(3/100))
    (f := fun x => f x*v x-g x*v x) (fun x hx => by
      have hx' : x ∈ Icc (0:ℝ) (1/2) := by
        rw [uIoc_of_le (by norm_num)] at hx; exact ⟨hx.1.le,hx.2⟩
      have hv := v_range hx'
      rw [← sub_mul, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg hv.1]
      exact mul_le_mul (h x hx') hv.2 hv.1 ((abs_nonneg _).trans (h x hx')))
  simpa using hh

end FejesToth.Bent
