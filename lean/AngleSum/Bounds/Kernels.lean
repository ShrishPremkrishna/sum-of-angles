import Mathlib.Tactic.LinearCombination
import AngleSum.Bounds.Interval
import AngleSum.ThreeLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Series-free positivity of the two scalar kernels. Write x = b - 1/2.
The even kernel reduces to a signed minimum with two rank-one terms removed.
The odd kernel reduces to an unsigned minimum with one term removed. -/

noncomputable section
namespace FejesToth.Angles
open Real

def delta (x : ℝ) : ℝ := x - sin (π * x) / 2

theorem centered_D (b : ℝ) : D b = delta (b - 1/2) := by
  unfold D Q h delta
  rw [show π * (b - 1/2) = π/2*b * 2 - π/2 by ring, sin_sub, cos_pi_div_two,
    sin_pi_div_two, mul_comm (π/2*b), cos_two_mul]
  linarith [sin_sq_add_cos_sq (π/2*b)]

theorem delta_lip (s t : ℝ) (hs : -(1/2) ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    |delta t - delta s| ≤ t-s := by
  have hπ := pi_pos
  have hm := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ π*s by nlinarith) (show π*t ≤ π/2 by nlinarith)
    (mul_le_mul_of_nonneg_left hst hπ.le)
  have h := abs_sin_sub_sin_le (π*t) (π*s)
  rw [abs_of_nonneg (sub_nonneg.mpr hm), ← mul_sub, abs_of_nonneg
    (mul_nonneg hπ.le (sub_nonneg.mpr hst))] at h
  unfold delta
  exact abs_le.mpr ⟨by nlinarith [pi_lt_four], by linarith⟩

theorem l_nonneg {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ l b := by
  have h := (abs_le.mp (delta_lip (b-1/2) (1/2) (by linarith [hb.1])
    (by linarith [hb.2]) le_rfl)).1
  rw [← centered_D, show delta (1/2) = 0 by rw [delta, ← div_eq_mul_one_div, sin_pi_div_two, sub_self]] at h
  unfold l J lam f
  unfold D at *
  linarith [hb.2]

private theorem w_cos (b : ℝ) : w b = 6/5 * (b-1/2) + cos (π*b)/10 := by
  unfold w J f lam D Q h
  rw [show π*b = 2*(π/2*b) by ring, cos_two_mul]
  linarith [sin_sq_add_cos_sq (π/2*b)]

theorem kernel_coordinates (b c : ℝ) :
    let x := b - 1/2
    let y := c - 1/2
    B b c = 6/5 * ((|x+y| - |x-y|)/2 - 2*x*y - 11/20*delta x * delta y) ∧
    C b c = 6/5 * ((1 - |x-y| - |x+y|)/2 - 1/12*cos (π*x)*cos (π*y)) := by
  let x := b - 1/2
  let y := c - 1/2
  have hp (a : ℝ) : cos (π * |a|) = cos (π * a) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]
  have hw (a : ℝ) : w a = (a-1/2) + delta (a-1/2) / 5 := by
    rw [← centered_D]
    unfold w J lam f D
    ring
  have hs : S₀ b c = 6/5*(1 - |x-y| - 1/2) - cos (π*x - π*y)/10 := by
    rw [S₀, w_cos, show b-c = x-y by unfold x y; ring, mul_sub π 1, mul_one,
      cos_pi_sub, hp, mul_sub]
    ring_nf
  have ht : P b c = 6/5*(|x+y| - 1/2) + cos (π*x + π*y)/10 := by
    rw [P, w_cos, show 1-b-c = -(x+y) by unfold x y; ring, abs_neg, hp, mul_add]
  change B b c = 6/5 * ((|x+y| - |x-y|)/2 - 2*x*y - 11/20*delta x * delta y) ∧
    C b c = 6/5 * ((1 - |x-y| - |x+y|)/2 - 1/12*cos (π*x)*cos (π*y))
  rw [B, C, hs, ht, hw, hw, centered_D, centered_D, cos_sub, cos_add]
  unfold x y delta f
  constructor <;> ring

def orient (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem minima (x y : ℝ) :
    (|x+y| - |x-y|)/2 = orient x * orient y * min |x| |y| ∧
    (1 - |x-y| - |x+y|)/2 = min (1/2 - |x|) (1/2 - |y|) := by
  unfold orient
  simp only [abs_eq_max_neg]
  split_ifs <;> norm_num <;> constructor <;> grind

variable {ι : Type*} [Fintype ι]

theorem B_psd (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    PSD (fun i j => B (b i) (b j)) := by
  let x := fun i => b i - 1/2
  have hx (i : ι) : |x i| ∈ Set.Icc (0 : ℝ) (1/2) := by
    unfold x
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩
  have hp := interval_psd (fun i => |x i|) delta 1 2 (11/20) hx (by simp [delta])
    (fun s t hs hst ht => by rw [one_mul]; exact delta_lip s t (by linarith) hst ht)
    (fun X Y => by
      refine ⟨2*X, Y, ?_⟩
      rw [show delta (1/2) = 0 by rw [delta, ← div_eq_mul_one_div, sin_pi_div_two, sub_self]]
      nlinarith [sq_nonneg Y])
  have he (z : ℝ) : orient z * |z| = z ∧ orient z * delta |z| = delta z := by
    unfold orient delta
    split_ifs with h
    · rw [abs_of_neg h, mul_neg π, sin_neg]
      constructor <;> ring
    · simp [abs_of_nonneg (le_of_not_gt h)]
  have hs := Matrix.posSemidef_gram ℝ (fun i => orient (x i))
  have heq : (fun i j => B (b i) (b j)) = fun i j =>
      (6/5 : ℝ) * (orient (x i) * orient (x j) * (min |x i| |x j| -
        2 * |x i| * |x j| - 11/20 * delta |x i| * delta |x j|)) := by
    funext i j
    rw [(kernel_coordinates _ _).1, (minima _ _).1]
    dsimp only [x] at *
    linear_combination
      (12/5 * (orient (b j-1/2) * |b j-1/2|)) * (he (b i-1/2)).1 +
      (12/5 * (b i-1/2)) * (he (b j-1/2)).1 +
      (33/50 * (orient (b j-1/2) * delta |b j-1/2|)) * (he (b i-1/2)).2 +
      (33/50 * delta (b i-1/2)) * (he (b j-1/2)).2
  rw [heq]
  have hsg : PSD (fun i j => orient (x i) * orient (x j)) := by
    simpa [PSD, Matrix.gram, Real.inner_apply, mul_comm] using hs
  exact (Matrix.PosSemidef.hadamard hsg hp).smul (by norm_num : (0 : ℝ) ≤ 6/5)

theorem C_psd (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    PSD (fun i j => C (b i) (b j)) := by
  let z := fun i => 1/2 - |b i - 1/2|
  let g := fun t => sin (π*t)
  have hz (i : ι) : z i ∈ Set.Icc (0 : ℝ) (1/2) :=
    ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩),
      sub_le_self _ (abs_nonneg _)⟩
  have hg (s t : ℝ) (_ : 0 ≤ s) (hst : s ≤ t) (_ : t ≤ 1/2) :
      |g t - g s| ≤ 4 * (t-s) := by
    apply (abs_sin_sub_sin_le _ _).trans
    rw [← mul_sub, abs_of_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hst))]
    exact mul_le_mul_of_nonneg_right pi_lt_four.le (sub_nonneg.mpr hst)
  have hp := interval_psd z g 4 0 (1/12) hz (by simp [g]) hg (fun X Y => by
    refine ⟨0,Y/8,?_⟩
    nlinarith [sq_nonneg Y])
  have he (i : ι) : g (z i) = cos (π*(b i - 1/2)) := by
    unfold g z
    rw [mul_sub, ← div_eq_mul_one_div, sin_pi_div_two_sub]
    rcases le_total 0 (b i - 1/2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]
  have heq : (fun i j => C (b i) (b j)) = fun i j =>
      (6/5 : ℝ) * (min (z i) (z j) - 0 * z i * z j - 1/12 * g (z i) * g (z j)) := by
    funext i j
    rw [(kernel_coordinates _ _).2, (minima _ _).2, he, he, zero_mul, zero_mul, sub_zero]
  rw [heq]
  exact Matrix.PosSemidef.smul hp (by norm_num : (0 : ℝ) ≤ 6/5)

end FejesToth.Angles
