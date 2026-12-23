import AngleSum.AllMeasures.Interval
import AngleSum.AllMeasures.Parameters

noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real

def bracket (F T b c : ℝ) := (S F b c+P F b c)/2 - 2*weight F b*weight F c - T*D b*D c

theorem ell_nonneg {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ ell b := by
  have hh := (abs_le.mp (delta_lip (b-1/2) (1/2) (by linarith [hb.1])
    (by linarith [hb.2]) le_rfl)).1
  rw [← centered_D, show delta (1/2) = 0 by
    rw [delta, ← div_eq_mul_one_div, sin_pi_div_two, sub_self]] at hh
  unfold ell
  linarith [hb.2]

private theorem weight_cos (F b : ℝ) :
    weight F b = (1+F)*(b-1/2) + F/2*cos (π*b) := by
  unfold weight D Q h
  rw [show π*b = 2*(π/2*b) by ring, cos_two_mul]
  linear_combination (-F) * sin_sq_add_cos_sq (π/2*b)

private theorem coordinates (F T b c : ℝ) :
    let x := b - 1/2
    let y := c - 1/2
    bracket F T b c = (1+F)*((|x+y|-|x-y|)/2-2*x*y) -
      (2*F*(1+F)+T)*delta x*delta y ∧
    C F b c = (1+F)*(1-|x-y|-|x+y|)/2-F/2*cos (π*x)*cos (π*y) := by
  let x := b - 1/2
  let y := c - 1/2
  have hp (a : ℝ) : cos (π * |a|) = cos (π * a) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]
  have hw (a : ℝ) : weight F a = (a-1/2) + F*delta (a-1/2) := by
    rw [← centered_D]; rfl
  have hs : S F b c = (1+F)*(1 - |x-y| - 1/2) - F/2*cos (π*x - π*y) := by
    rw [S, weight_cos, show b-c = x-y by unfold x y; ring, mul_sub π 1, mul_one,
      cos_pi_sub, hp, mul_sub]
    ring_nf
  have ht : P F b c = (1+F)*(|x+y| - 1/2) + F/2*cos (π*x + π*y) := by
    rw [P, weight_cos, show 1-b-c = -(x+y) by unfold x y; ring, abs_neg, hp, mul_add]
  dsimp only
  rw [bracket, C, hs, ht, hw, hw, centered_D, centered_D, cos_sub, cos_add]
  unfold x y delta
  constructor <;> ring

private theorem minima (x y : ℝ) :
    (|x+y| - |x-y|)/2 = orient x * orient y * min |x| |y| ∧
    (1 - |x-y| - |x+y|)/2 = min (1/2 - |x|) (1/2 - |y|) := by
  unfold orient
  simp only [abs_eq_max_neg]
  split_ifs <;> norm_num <;> constructor <;> grind

variable {ι : Type*}

theorem outer (x : ι → ℝ) : PSD (fun i j => x i * x j) := by
  simpa [PSD, Matrix.gram, Real.inner_apply, mul_comm] using Matrix.posSemidef_gram ℝ x

theorem add {A B : ι → ι → ℝ} (ha : PSD A) (hb : PSD B) :
    PSD (fun i j => A i j + B i j) := Matrix.PosSemidef.add ha hb
theorem scale {A : ι → ι → ℝ} (ha : PSD A) {r : ℝ} (hr : 0 ≤ r) :
    PSD (fun i j => r * A i j) := Matrix.PosSemidef.smul ha hr
theorem prod {A B : ι → ι → ℝ} (ha : PSD A) (hb : PSD B) :
    PSD (fun i j => A i j * B i j) := Matrix.PosSemidef.hadamard ha hb

variable [Fintype ι]

theorem bracket_psd (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    {F T : ℝ} (hF : 0 ≤ F) (ht : 0 ≤ (1+F)*8.55 - (2*F*(1+F)+T)) :
    PSD (fun i j => bracket F T (b i) (b j)) := by
  let x := fun i => b i - 1/2
  have hx (i : ι) : |x i| ∈ Set.Icc (0 : ℝ) (1/2) := by
    unfold x
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩
  have hp := prod (outer fun i => orient (x i)) (sharp_delta _ hx)
  have he (z : ℝ) : orient z * |z| = z ∧ orient z * delta |z| = delta z := by
    unfold orient delta
    split_ifs with h
    · rw [abs_of_neg h, mul_neg π, sin_neg]
      constructor <;> ring
    · simp [abs_of_nonneg (le_of_not_gt h)]
  have heq : (fun i j => bracket F T (b i) (b j)) = fun i j =>
      (1+F)*(orient (x i)*orient (x j)*(min |x i| |x j| -
      2*|x i| * |x j| - 8.55*delta |x i| * delta |x j|)) +
      ((1+F)*8.55 - (2*F*(1+F)+T))*(delta (x i)*delta (x j)) := by
    funext i j
    rw [(coordinates _ _ _ _).1, (minima _ _).1]
    change (1+F)*(orient (x i)*orient (x j)*min |x i| |x j| - 2*x i*x j) -
      (2*F*(1+F)+T)*delta (x i)*delta (x j) = _
    linear_combination
      (2*(1+F)*(orient (x j)*|x j|)) * (he (x i)).1 +
      (2*(1+F)*x i) * (he (x j)).1 +
      (8.55*(1+F)*(orient (x j)*delta |x j|)) * (he (x i)).2 +
      (8.55*(1+F)*delta (x i)) * (he (x j)).2
  rw [heq]
  exact add (scale hp (by positivity)) (scale (outer _) ht)

theorem odd_psd (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    {F : ℝ} (hF : 0 ≤ F) (ht : F ≤ 2) : PSD (fun i j => C F (b i) (b j)) := by
  let z := fun i => 1/2 - |b i - 1/2|
  have hz (i : ι) : z i ∈ Set.Icc (0 : ℝ) (1/2) :=
    ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩),
      sub_le_self _ (abs_nonneg _)⟩
  have he (i : ι) : sin (π*z i) = cos (π*(b i - 1/2)) := by
    unfold z
    rw [mul_sub, ← div_eq_mul_one_div, sin_pi_div_two_sub]
    rcases le_total 0 (b i - 1/2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, cos_neg]
  have heq : (fun i j => C F (b i) (b j)) = fun i j =>
      (1+F)*(min (z i) (z j) - 1/3*sin (π*z i)*sin (π*z j)) +
      ((1+F)/3-F/2)*(sin (π*z i)*sin (π*z j)) := by
    funext i j
    rw [(coordinates F 0 _ _).2, mul_div_assoc, (minima _ _).2, he, he]
    unfold z
    ring
  rw [heq]
  exact add (scale (sharp_sin _ hz) (by positivity)) (scale (outer _) (by linarith))

end FejesToth.AllMeasures
