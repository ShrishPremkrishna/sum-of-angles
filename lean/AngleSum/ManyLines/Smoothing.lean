import AngleSum.ManyLines.LemmaU
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The smoothing lemma. With x and y + z fixed, moving y and z apart does not decrease `weighted`.
Here x, y, z are the similarities of three lines in radians, and `side x y z` bounds the similarity of
the pair x after projection along the line it does not contain. -/

noncomputable section
namespace FejesToth.ManyLines
open Real Set

def sinSide (x y z : ℝ) : ℝ := (sin x + sin y * sin z) / (cos y * cos z)
def side (x y z : ℝ) : ℝ := arcsin (sinSide x y z)

/-- N(x, y, z) of the notes. -/
def weighted (x y z : ℝ) : ℝ :=
  (π / 2 - y - z) * side x y z + (π / 2 - z - x) * side y z x + (π / 2 - x - y) * side z x y

theorem side_comm (x y z : ℝ) : side x y z = side x z y := by
  simp only [side, sinSide, mul_comm]

theorem weighted_rotate (x y z : ℝ) : weighted x y z = weighted y z x := by
  unfold weighted; ring

theorem weighted_swap (x y z : ℝ) : weighted x y z = weighted x z y := by
  unfold weighted
  rw [side_comm x y z, side_comm y z x, side_comm z x y]; ring

theorem hasDerivAt_arcsin' {u : ℝ → ℝ} {u' k t : ℝ} (hu : HasDerivAt u u' t) (hk : 0 < k)
    (h : u t ^ 2 + k ^ 2 = 1) : HasDerivAt (fun s => arcsin (u s)) (u' / k) t := by
  have h1 : u t ≠ -1 := fun e => by rw [e] at h; nlinarith
  have h2 : u t ≠ 1 := fun e => by rw [e] at h; nlinarith
  refine ((hasDerivAt_arcsin h1 h2).comp t hu).congr_deriv ?_
  rw [show 1 - u t ^ 2 = k ^ 2 by linarith, sqrt_sq hk.le]
  ring

/-- sin (arcsin u - arcsin v) from the two cosines, and x ≥ sin x. -/
theorem arcsin_sub_ge {u v k l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (h1 : u ^ 2 + k ^ 2 = 1) (h2 : v ^ 2 + l ^ 2 = 1) (h : 0 ≤ u * l - k * v) :
    u * l - k * v ≤ arcsin u - arcsin v := by
  have hs : sin (arcsin u - arcsin v) = u * l - k * v := by
    rw [sin_sub, cos_arcsin, cos_arcsin, show 1 - u ^ 2 = k ^ 2 by linarith,
      show 1 - v ^ 2 = l ^ 2 by linarith, sqrt_sq hk, sqrt_sq hl,
      sin_arcsin (by linarith) (by nlinarith), sin_arcsin (by linarith) (by nlinarith)]
  rw [← hs]
  apply Real.sin_le
  by_contra hn
  have := sin_neg_of_neg_of_neg_pi_lt (not_le.mp hn)
    (by linarith [arcsin_nonneg.mpr hu, arcsin_le_pi_div_two v, pi_pos])
  linarith

/-- The derivative along y = τ + t, z = τ - t, and its sign. -/
theorem weighted_deriv {x τ t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t ≤ τ) (hS : x + 2 * τ < π / 2) :
    ∃ N' : ℝ, HasDerivAt (fun s => weighted x (τ + s) (τ - s)) N' t ∧ (0 < t → 0 ≤ N') := by
  have hpi := pi_pos
  have ha : 0 < cos (τ + t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hb : 0 < cos (τ - t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hq : 0 ≤ sin (τ + t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hr : 0 ≤ sin (τ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hqr : 0 ≤ sin (τ + t) - sin (τ - t) :=
    sub_nonneg.mpr (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
  have hJ : 0 < cos (τ + t) * cos (τ - t) - sin (τ + t) * sin (τ - t) - sin x := by
    rw [← cos_add, show τ + t + (τ - t) = 2 * τ by ring, ← cos_pi_div_two_sub x]
    exact sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
  -- the numbers in the bracket, in terms of τ and t
  have t1 : cos (τ + t) * cos (τ - t) + sin (τ + t) * sin (τ - t) = cos (2 * t) := by
    rw [← cos_sub]; ring_nf
  have t2 : sin (τ + t) * cos (τ - t) - cos (τ + t) * sin (τ - t) = 2 * sin t * cos t := by
    rw [← sin_sub, ← sin_two_mul]; ring_nf
  have t3 : sin (τ + t) - sin (τ - t) = 2 * sin t * cos τ := by rw [sin_add, sin_sub]; ring
  have t4 : cos (τ + t) = cos τ * cos t - sin τ * sin t := cos_add _ _
  have t5 : cos (τ - t) = cos τ * cos t + sin τ * sin t := cos_sub _ _
  have hU := fun h0 : 0 < t => lemmaU hx h0 h hS
  have pa := sin_sq_add_cos_sq (τ + t)
  have pb := sin_sq_add_cos_sq (τ - t)
  have pe := sin_sq_add_cos_sq x
  have dy : HasDerivAt (fun s => τ + s) 1 t := (hasDerivAt_id t).const_add τ
  have dz : HasDerivAt (fun s => τ - s) (-1) t := (hasDerivAt_id t).const_sub τ
  have dq := dy.sin
  have dr := dz.sin
  have da := dy.cos
  have db := dz.cos
  have hbr : 0 < t → 0 ≤ -(π / 2 - 2 * τ) *
      (sin (τ + t) * cos (τ - t) - cos (τ + t) * sin (τ - t)) +
      (π / 2 - (τ - t) - x) * cos (τ + t) - (π / 2 - x - (τ + t)) * cos (τ - t) +
      (cos (τ + t) * cos (τ - t) + sin (τ + t) * sin (τ - t) + sin x) *
        (sin (τ + t) - sin (τ - t)) / (1 + sin x) := fun h0 => by
    rw [t1, t2, t3, t4, t5]
    have := hU h0
    calc _ ≤ 2 * _ := mul_nonneg zero_le_two this
      _ = _ := by ring
  clear t1 t2 t3 t4 t5 hU
  unfold weighted side sinSide
  set a := cos (τ + t) with a_def
  set b := cos (τ - t) with b_def
  set q := sin (τ + t) with q_def
  set r := sin (τ - t) with r_def
  set p := sin x
  set e := cos x
  set R := √((a * b - q * r - p) * (a * b + q * r + p)) with hRdef
  have hR2 : R ^ 2 = (a * b - q * r - p) * (a * b + q * r + p) := sq_sqrt (by positivity)
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have hA : ((p + q * r) / (a * b)) ^ 2 + (R / (a * b)) ^ 2 = 1 := by
    field_simp
    rw [hR2]; ring
  have hB : ((q + r * p) / (b * e)) ^ 2 + (R / (b * e)) ^ 2 = 1 := by
    field_simp
    rw [hR2]
    linear_combination b ^ 2 * pa - b ^ 2 * pe - (q ^ 2 - p ^ 2) * pb
  have hC : ((r + p * q) / (e * a)) ^ 2 + (R / (e * a)) ^ 2 = 1 := by
    field_simp
    rw [hR2]
    linear_combination a ^ 2 * pb - a ^ 2 * pe - (r ^ 2 - p ^ 2) * pa
  have dA := hasDerivAt_arcsin' (u := fun s => (p + sin (τ + s) * sin (τ - s)) /
    (cos (τ + s) * cos (τ - s))) (((dq.mul dr).const_add p).div (da.mul db)
      (mul_pos ha hb).ne') (div_pos hR (mul_pos ha hb)) hA
  replace dA := dA.congr_deriv (show _ = -((a * b - q * r - p) * (q * b - a * r)) / (R * (a * b)) by
    simp only [Pi.mul_apply, ← a_def, ← b_def, ← q_def, ← r_def]; field_simp; ring)
  have dB := hasDerivAt_arcsin' (u := fun s => (sin (τ + s) + sin (τ - s) * p) /
    (cos (τ - s) * e)) ((dq.add (dr.mul_const p)).div (db.mul_const e)
      (mul_pos hb he).ne') (div_pos hR (mul_pos hb he)) hB
  replace dB := dB.congr_deriv (show _ = (a * b - q * r - p) / (R * b) by
    simp only [Pi.add_apply, ← b_def, ← q_def, ← r_def]; field_simp; linear_combination (-p) * pb)
  have dC := hasDerivAt_arcsin' (u := fun s => (sin (τ - s) + p * sin (τ + s)) /
    (e * cos (τ + s))) ((dr.add (dq.const_mul p)).div (da.const_mul e)
      (mul_pos he ha).ne') (div_pos hR (mul_pos he ha)) hC
  replace dC := dC.congr_deriv (show _ = -(a * b - q * r - p) / (R * a) by
    simp only [Pi.add_apply, ← a_def, ← q_def, ← r_def]; field_simp; linear_combination p * pa)
  have w1 : HasDerivAt (fun s => π / 2 - (τ + s) - (τ - s)) (-1 - -1) t :=
    (dy.const_sub (π / 2)).sub dz
  have w2 : HasDerivAt (fun s => π / 2 - (τ - s) - x) (- -1) t :=
    (dz.const_sub (π / 2)).sub_const x
  have w3 : HasDerivAt (fun s => π / 2 - x - (τ + s)) (-1) t := dy.const_sub (π / 2 - x)
  refine ⟨_, ((w1.mul dA).add (w2.mul dB)).add (w3.mul dC), fun h0 => ?_⟩
  have hX : (q + r * p) / (b * e) * (R / (e * a)) - R / (b * e) * ((r + p * q) / (e * a)) =
      R * (q - r) / ((1 + p) * (a * b)) := by
    have hp1 : 1 + p ≠ 0 := by positivity
    have := he.ne'
    field_simp
    linear_combination (-(q - r)) * pe
  have hY : R * (q - r) / ((1 + p) * (a * b)) = (a * b - q * r - p) / (R * (a * b)) *
      ((a * b + q * r + p) * (q - r) / (1 + p)) := by
    have hp1 : 1 + p ≠ 0 := by positivity
    field_simp
    rw [hR2]
    ring
  have hBC := arcsin_sub_ge (by positivity) (by positivity) (by positivity) (by positivity) hB hC
    (by rw [hX]; positivity)
  rw [hX, hY] at hBC
  have hP := mul_nonneg (div_pos hJ (mul_pos hR (mul_pos ha hb))).le (hbr h0)
  refine hP.trans ?_
  rw [mul_add]
  refine (add_le_add_right hBC _).trans (le_of_eq ?_)
  simp only [← a_def, ← b_def, ← q_def, ← r_def]
  generalize arcsin ((q + r * p) / (b * e)) = B
  generalize arcsin ((r + p * q) / (e * a)) = C
  field_simp
  ring

theorem smoothing_aux {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hyz : z ≤ y)
    (hS : x + y + z < π / 2) : weighted x y z ≤ weighted x (y + z) 0 := by
  have hd {t : ℝ} (ht : t ∈ Icc ((y - z) / 2) ((y + z) / 2)) := weighted_deriv
    (x := x) (τ := (y + z) / 2) (t := t) hx (by linarith [ht.1]) ht.2 (by linarith)
  have hm : MonotoneOn (fun s => weighted x ((y + z) / 2 + s) ((y + z) / 2 - s))
      (Icc ((y - z) / 2) ((y + z) / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have hs := (hd (interior_subset ht)).choose_spec
    rw [hs.1.deriv]
    rw [interior_Icc] at ht
    exact hs.2 (by linarith [ht.1])
  have := hm (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  simp only at this
  convert this using 2 <;> ring

/-- The smoothing lemma. -/
theorem smoothing {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hS : x + y + z < π / 2) : weighted x y z ≤ weighted x (y + z) 0 := by
  rcases le_total z y with h | h
  · exact smoothing_aux hx hz h hS
  · rw [weighted_swap, add_comm y z]
    exact smoothing_aux hx hy h (by linarith)

/-- The proposition of the notes: N(x, y, z) ≤ (π/2) (x + y + z). -/
theorem weighted_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hS : x + y + z < π / 2) : weighted x y z ≤ π / 2 * (x + y + z) := by
  have h1 := smoothing hx hy hz hS
  have h2 := smoothing le_rfl hx (add_nonneg hy hz) (by linarith)
  rw [weighted_rotate 0 x] at h2
  have h3 : weighted 0 (x + (y + z)) 0 = π / 2 * (x + y + z) := by
    have : arcsin (sin (x + (y + z))) = x + (y + z) :=
      arcsin_sin (by linarith) (by linarith)
    simp [weighted, side, sinSide, this]
    ring
  linarith

end FejesToth.ManyLines
