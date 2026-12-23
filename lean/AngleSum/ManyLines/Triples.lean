import AngleSum.ManyLines.Smoothing
import AngleSum.Bounds.Geometry

/-! The three-line inequality (T), first for three inner products and then for unit vectors. -/

noncomputable section
namespace FejesToth.ManyLines
open Real Submodule FejesToth.Angles
open scoped RealInnerProductSpace

/-- The inner product of the normalized projections of two unit vectors with inner product x along a
third, whose inner products with them are y and z. -/
def projected (x y z : ℝ) : ℝ := (x - y * z) / (√(1 - y ^ 2) * √(1 - z ^ 2))

theorem K_eq (t : ℝ) : arcsin |t| = π / 2 * K t := by
  rw [K, h, mul_div_cancel₀ _ (by positivity)]

theorem K_nonneg (t : ℝ) : 0 ≤ K t := div_nonneg (arcsin_nonneg.mpr (abs_nonneg t)) h_pos.le

theorem K_le_one (t : ℝ) : K t ≤ 1 := (div_le_one h_pos).mpr (arcsin_le_pi_div_two _)

/-- The projected similarity is at most `side`. -/
theorem projected_le {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    π / 2 * K (projected x y z) ≤ side (arcsin |x|) (arcsin |y|) (arcsin |z|) := by
  rw [← K_eq, side, sinSide, sin_arcsin (by linarith [abs_nonneg x]) hx,
    sin_arcsin (by linarith [abs_nonneg y]) hy, sin_arcsin (by linarith [abs_nonneg z]) hz,
    cos_arcsin, cos_arcsin, sq_abs, sq_abs, projected]
  apply arcsin_le_arcsin
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ √(1 - y ^ 2) * √(1 - z ^ 2))]
  gcongr
  rw [← abs_mul]
  exact abs_sub _ _

/-- (T) for real numbers. No condition on the Gram determinant is needed. -/
theorem triple_scalar {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    K (projected x y z) * (1 - K y - K z) + K (projected y z x) * (1 - K z - K x) +
      K (projected z x y) * (1 - K x - K y) ≤ K x + K y + K z := by
  have hpi := pi_pos
  have x0 := K_nonneg x
  have y0 := K_nonneg y
  have z0 := K_nonneg z
  have A0 := K_nonneg (projected x y z)
  have B0 := K_nonneg (projected y z x)
  have C0 := K_nonneg (projected z x y)
  rcases le_or_gt 1 (K x + K y + K z) with hS | hS
  · have e1 := mul_nonneg (K_nonneg x) (sub_nonneg.mpr (K_le_one (projected x y z)))
    have e2 := mul_nonneg (K_nonneg y) (sub_nonneg.mpr (K_le_one (projected y z x)))
    have e3 := mul_nonneg (K_nonneg z) (sub_nonneg.mpr (K_le_one (projected z x y)))
    have e4 := mul_nonneg (sub_nonneg.mpr hS) (add_nonneg (add_nonneg A0 B0) C0)
    linarith
  · have hw := weighted_le (arcsin_nonneg.mpr (abs_nonneg x)) (arcsin_nonneg.mpr (abs_nonneg y))
      (arcsin_nonneg.mpr (abs_nonneg z)) (by rw [K_eq, K_eq, K_eq]; nlinarith)
    have a1 := mul_le_mul_of_nonneg_left (projected_le hx hy hz)
      (show 0 ≤ π / 2 * (1 - K y - K z) from mul_nonneg (by positivity) (by linarith))
    have a2 := mul_le_mul_of_nonneg_left (projected_le hy hz hx)
      (show 0 ≤ π / 2 * (1 - K z - K x) from mul_nonneg (by positivity) (by linarith))
    have a3 := mul_le_mul_of_nonneg_left (projected_le hz hx hy)
      (show 0 ≤ π / 2 * (1 - K x - K y) from mul_nonneg (by positivity) (by linarith))
    rw [weighted] at hw
    simp only [K_eq] at hw a1 a2 a3
    refine le_of_mul_le_mul_left (a := (π / 2) ^ 2) ?_ (by positivity)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized projection of y onto the hyperplane perpendicular to v. -/
def project (v : E) (hv : ‖v‖ = 1) (y : E) : (ℝ ∙ v)ᗮ := ‖residual v hv y‖⁻¹ • residual v hv y

theorem project_norm {v y : E} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (h : K ⟪v, y⟫ < 1) :
    ‖project v hv y‖ = 1 := by
  have hn : residual v hv y ≠ 0 := fun h0 => h.ne ((residual_norm hv hy).2 h0)
  rw [project, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem project_inner {v y z : E} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ⟪project v hv y, project v hv z⟫ = projected ⟪y, z⟫ ⟪v, y⟫ ⟪v, z⟫ := by
  rw [project, project, real_inner_smul_left, real_inner_smul_right, residual_inner,
    (residual_norm hv hy).1, (residual_norm hv hz).1, projected, div_eq_mul_inv, mul_inv]
  ring

/-- What (T) sums over the three choices of v among three lines. -/
def term (v y z : E) : ℝ :=
  K ⟪y, z⟫ - K (projected ⟪y, z⟫ ⟪v, y⟫ ⟪v, z⟫) * (1 - K ⟪v, y⟫ - K ⟪v, z⟫)

/-- (T) for unit vectors. -/
theorem triple {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ term x y z + term y z x + term z x y := by
  have hh {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |⟪v, w⟫| ≤ 1 := by
    simpa [hv, hw] using abs_real_inner_le_norm v w
  have := triple_scalar (hh hy hz) (hh hz hx) (hh hx hy)
  have hs (a b c : ℝ) : projected a b c = projected a c b := by
    simp only [projected, mul_comm]
  unfold term
  rw [real_inner_comm z x, real_inner_comm x y, real_inner_comm y z,
    hs ⟪y, z⟫ ⟪x, y⟫, hs ⟪z, x⟫ ⟪y, z⟫ ⟪x, y⟫, hs ⟪x, y⟫ ⟪z, x⟫]
  linarith

end FejesToth.ManyLines
