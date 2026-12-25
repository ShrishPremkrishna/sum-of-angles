import AngleSum.Sharp.Statements
import AngleSum.Bounds.Measures

/-! From weighted finite sets to angles in radians and to all probability measures, for any `top`. The
proofs are those of `AllMeasures.Bounds`. -/
noncomputable section
namespace FejesToth.Sharp
open FejesToth.Angles Real MeasureTheory
open scoped RealInnerProductSpace

variable {top : ℕ}

theorem uniform_of (hw : WeightedBound top) {d N : ℕ} (hd : 0 < d) (hu : d ≤ top)
    (x : Fin N → Space d) (hx : ∀ i, ‖x i‖ = 1) :
    (N:ℝ)^2/d ≤ ∑ i, ∑ j, K ⟪x i,x j⟫ := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] using hw hd hu x hx (fun _ => 1) (fun _ => zero_le_one)

theorem radians_of (hw : WeightedBound top) : AngleBound top := by
  intro d N hd hu x hx
  have he (a : ℝ) : arccos |a| = h - h * K a := by
    rw [K, mul_div_cancel₀ _ h_pos.ne']
    rfl
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ ≤ h * _
  linarith [mul_le_mul_of_nonneg_left (uniform_of hw hd hu x hx) h_pos.le]

theorem probability_of (hw : WeightedBound top) : MeasureBound top := by
  intro d hd hu μ hμ
  apply probability_bound μ
  · intro x y
    rw [real_inner_comm]
  · intro x
    rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow, K, abs_one, arcsin_one]
    exact div_self h_pos.ne'
  · unfold Function.uncurry K
    fun_prop
  · intro k x
    rw [one_div, inv_mul_eq_div]
    exact uniform_of hw hd hu (fun i => (x i : Space d)) (fun i => sphere_unit (x i))

theorem probability_radians_of (hp' : MeasureBound top) : MeasureAngleBound top := by
  intro d hd hu μ hμ
  let F := fun x y : Sphere d => K ⟪(x : Space d),(y : Space d)⟫
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry K; fun_prop
  have hp : Integrable (fun x => ∫ y, F x y ∂μ) μ :=
    (hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (.of_compactSpace _)).integral_prod_left
  have he (x : Sphere d) :
      (∫ y, arccos |⟪(x : Space d),(y : Space d)⟫| ∂μ) = h - h * (∫ y, F x y ∂μ) := by
    have he' (a : ℝ) : arccos |a| = h - h*K a := by rw [K, mul_div_cancel₀ _ h_pos.ne']; rfl
    have hi : Integrable (F x) μ := (show Continuous (F x) by unfold F K; fun_prop)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [he']
    unfold F at hi ⊢
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hp.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, mul_sub, mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hp' hd hu μ hμ) h_pos.le) _

end FejesToth.Sharp
