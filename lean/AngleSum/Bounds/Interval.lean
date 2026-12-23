import AngleSum.Bounds.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite version of the interval indicator Gram argument.
The quadratic form for min(x,y) dominates the two linear functionals
corresponding to the constant function and a bounded slope. -/

namespace FejesToth.Angles
variable {ι : Type*}

/-- Energy charged to the interval [0,t]. The cross term telescopes. -/
private def cost (g : ℝ → ℝ) (L a b t : ℝ) : ℝ :=
  (a^2 + b^2 * L^2) * t + 2*a*b*g t

private theorem cost_mono {g : ℝ → ℝ} {L t s : ℝ} (a b : ℝ) (hst : s ≤ t)
    (hg : |g t - g s| ≤ L * (t-s)) : cost g L a b s ≤ cost g L a b t := by
  have h := mul_le_mul_of_nonneg_left hg (abs_nonneg (2*a*b))
  rw [← abs_mul] at h
  have h' := mul_nonneg (sq_nonneg (|a| - |b| * L)) (sub_nonneg.mpr hst)
  rw [abs_mul  (2*a) b, abs_mul 2 a, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  unfold cost
  simp only [sub_sq, mul_pow, sq_abs] at h'
  linarith [(abs_le.mp h).1]

/-- Remove the largest interval, absorbing its indicator into the constant
on the remaining interval. No integration or choice of partition is needed. -/
theorem interval_bound (s : Finset ι) (x m : ι → ℝ) (g : ℝ → ℝ) (L : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hg0 : g 0 = 0)
    (hg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 → |g t - g s| ≤ L * (t-s))
    (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hu : ∀ i ∈ s, x i ≤ t) :
    2*a*(∑ i ∈ s, m i * x i) + 2*b*(∑ i ∈ s, m i * g (x i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, m i * m j * min (x i) (x j)) +
      ((a^2 + b^2 * L^2) * t + 2*a*b*g t) := by
  classical
  induction s using Finset.induction_on_max_value x generalizing a t with
  | empty =>
    simpa [cost, hg0] using cost_mono a b ht (hg 0 t le_rfl ht ht')
  | insert k s hk hs ih =>
    have hkt := hu k (Finset.mem_insert_self _ _)
    have hi := ih (a - m k) (x k) (hx k) (hkt.trans ht') hs
    have hc := cost_mono a b hkt (hg _ _ (hx k) hkt ht')
    have hrow : (∑ j ∈ s, m k * m j * min (x k) (x j)) =
        m k * ∑ j ∈ s, m j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_right (hs j hj), mul_assoc]
    have hcol : (∑ i ∈ s, m i * m k * min (x i) (x k)) =
        m k * ∑ i ∈ s, m i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (hs i hi)]; ring
    simp only [Finset.sum_insert hk, min_self, Finset.sum_add_distrib, hrow, hcol]
    unfold cost at hc
    linarith

theorem interval_psd [Fintype ι] (x : ι → ℝ) (g : ℝ → ℝ) (L A B : ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1/2)) (hg0 : g 0 = 0)
    (hg : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 → |g t - g s| ≤ L * (t-s))
    (hc : ∀ X Y : ℝ, ∃ a b : ℝ, A * X^2 + B * Y^2 +
      ((a^2 + b^2 * L^2) * (1/2) + 2*a*b*g (1/2)) ≤ 2*a*X + 2*b*Y) :
    PSD (fun i j => min (x i) (x j) - A * x i * x j - B * g (x i) * g (x j)) := by
  refine psd_iff.mpr ⟨fun i j => by rw [min_comm]; ring, ?_⟩
  intro m
  obtain ⟨a,b,hab⟩ := hc (∑ i, m i * x i) (∑ i, m i * g (x i))
  have h := hab.trans (interval_bound Finset.univ x m g L (fun i => (hx i).1)
    hg0 hg a b _ (by norm_num) le_rfl fun i _ => (hx i).2)
  have he (F : ι → ℝ) (c : ℝ) :
      (∑ i, ∑ j, m i * m j * (c * F i * F j)) = c * (∑ i, m i * F i)^2 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he x A, he (fun i => g (x i)) B]
  linarith

end FejesToth.Angles
