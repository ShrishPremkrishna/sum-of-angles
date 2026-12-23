import AngleSum.Bounds.Kernels
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Sharp version of the interval Gram estimate. The primitive charges
each interval the integral of the *square* of the test function.
The slope bound alone loses too much for the last few dimensions. -/
noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real
variable {ι : Type*}

def wave (u v x : ℝ) := u*x + v*sin (π*x)

private def cost (u v a b x : ℝ) :=
  (a+b*u)^2*x + 2*(a+b*u)*(b*v)*sin (π*x) +
    (b*v)^2*(π^2/2*x + π/4*sin (2*(π*x)))

private theorem cost_mono (u v a b : ℝ) : Monotone (cost u v a b) := by
  apply monotone_of_hasDerivAt_nonneg (f' := fun t => (a+b*u+b*v*π*cos (π*t))^2)
  · intro x
    have hx := hasDerivAt_id' x
    have hp := hx.const_mul π
    have hd := ((hx.const_mul ((a+b*u)^2)).fun_add
      (hp.sin.const_mul (2*(a+b*u)*(b*v)))).fun_add
      (((hx.const_mul (π^2/2)).fun_add (((hp.const_mul 2).sin).const_mul (π/4))).const_mul
        ((b*v)^2))
    convert hd using 1
    · rfl
    rw [cos_two_mul]
    ring
  · intro t
    exact sq_nonneg _

private theorem estimate (s : Finset ι) (x m : ι → ℝ) (u v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (a b t : ℝ) (ht : 0 ≤ t) (hu : ∀ i ∈ s, x i ≤ t) :
    2*a*(∑ i ∈ s, m i * x i) + 2*b*(∑ i ∈ s, m i * wave u v (x i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, m i * m j * min (x i) (x j)) + cost u v a b t := by
  classical
  induction s using Finset.induction_on_max_value x generalizing a t with
  | empty => simpa [cost] using cost_mono u v a b ht
  | insert k s hk hs ih =>
    have hi := ih (a - m k) (x k) (hx k) hs
    have hc := cost_mono u v a b (hu k (Finset.mem_insert_self _ _))
    have hrow : (∑ j ∈ s, m k * m j * min (x k) (x j)) =
        m k * ∑ j ∈ s, m j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_right (hs j hj), mul_assoc]
    have hcol : (∑ i ∈ s, m i * m k * min (x i) (x k)) =
        m k * ∑ i ∈ s, m i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (hs i hi)]; ring
    simp only [Finset.sum_insert hk, min_self, Finset.sum_add_distrib, hrow, hcol]
    unfold cost wave at *
    linarith only [hi,hc]

private theorem sharp [Fintype ι] (x : ι → ℝ) (u v A B : ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1/2))
    (hc : ∀ X Y : ℝ, ∃ a b : ℝ, A * X^2 + B * Y^2 +
      cost u v a b (1/2) ≤ 2*a*X + 2*b*Y) :
    PSD (fun i j => min (x i) (x j) - A * x i * x j -
      B * wave u v (x i) * wave u v (x j)) := by
  refine psd_iff.mpr ⟨fun i j => by rw [min_comm]; ring, ?_⟩
  intro m
  obtain ⟨a,b,hab⟩ := hc (∑ i, m i * x i) (∑ i, m i * wave u v (x i))
  have hh := hab.trans (estimate Finset.univ x m u v (fun i => (hx i).1)
    a b _ (by norm_num) fun i _ => (hx i).2)
  have he (F : ι → ℝ) (c : ℝ) :
      (∑ i, ∑ j, m i * m j * (c * F i * F j)) = c * (∑ i, m i * F i)^2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he x A, he (fun i => wave u v (x i)) B]
  linarith

private theorem pi_sq : π^2 ≤ 9.87 := by nlinarith [pi_lt_d4, pi_pos]

theorem sharp_delta [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1/2)) :
    PSD (fun i j => min (x i) (x j) - 2*x i*x j - 8.55*delta (x i)*delta (x j)) := by
  have he (z : ℝ) : delta z = wave 1 (-1/2) z := by unfold delta wave; ring
  simp_rw [he]
  apply sharp _ _ _ _ _ hx
  intro X Y
  refine ⟨2*X, 8.55*Y, ?_⟩
  rw [cost, show π*(1/2) = π/2 by ring, sin_pi_div_two, show 2*(π/2) = π by ring, sin_pi]
  linarith only [mul_le_mul_of_nonneg_right pi_sq (sq_nonneg Y), sq_nonneg Y]

theorem sharp_sin [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1/2)) :
    PSD (fun i j => min (x i) (x j) - 1/3*sin (π*x i)*sin (π*x j)) := by
  have hh := sharp x 0 1 0 (1/3) hx (fun X Y => by
    refine ⟨0,Y/3,?_⟩
    rw [cost, show π*(1/2) = π/2 by ring, sin_pi_div_two, show 2*(π/2) = π by ring, sin_pi]
    linarith only [mul_le_mul_of_nonneg_right pi_sq (sq_nonneg Y), sq_nonneg Y])
  simpa [wave] using hh

end FejesToth.AllMeasures
