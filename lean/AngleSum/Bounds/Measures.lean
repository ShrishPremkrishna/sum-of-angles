import AngleSum.Bounds.Finite
import AngleSum.Bounds.Sampling

/-! Probability measures on the unit sphere. The two integrals are
independent draws, including the contribution of coincident atoms. -/

noncomputable section
namespace FejesToth.Angles
open MeasureTheory Real
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem sphere_unit (x : Sphere d) : ‖(x : Space d)‖ = 1 := by
  simp

theorem measure_mixed (hI : FejesToth.I) : MeasureMixedBound := by
  intro d hd μ hμ
  apply probability_bound μ
  · intro x y
    rw [real_inner_comm]
  · intro x
    rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow, K, abs_one, arcsin_one,
      show π/2 / h = 1 from div_self h_pos.ne']
    norm_num
  · unfold Function.uncurry K
    fun_prop
  · intro k x
    have h := mixed hI hd (fun i => (x i : Space d)) (fun i => sphere_unit (x i))
      (fun _ => 1) (fun _ => zero_le_one)
    rw [one_div, inv_mul_eq_div]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul] using h

theorem measure_tight (hI : FejesToth.I) : MeasureTightBound := by
  intro d hd μ hμ ht
  let F := fun x y : Sphere d => K ⟪(x : Space d),(y : Space d)⟫
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry K; fun_prop
  have hp : Integrable (fun x => ∫ y, F x y ∂μ) μ :=
    (hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (.of_compactSpace _)).integral_prod_left
  have he (x : Sphere d) :
      (∫ y, (3/5 * F x y + 2/5 * ⟪(x : Space d),(y : Space d)⟫^2) ∂μ) =
        3/5 * (∫ y, F x y ∂μ) + 2/5 * (1/(d:ℝ)) := by
    have hk : Continuous (fun y : Sphere d => 3/5 * F x y) := by unfold F K; fun_prop
    have hq : Continuous (fun y : Sphere d => (2:ℝ)/5 * ⟪(x : Space d),(y : Space d)⟫^2) := by
      fun_prop
    rw [integral_add (hk.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hq.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_const_mul, ht, sphere_unit, one_pow]
  have h := measure_mixed hI hd μ hμ
  unfold F at he hp
  simp_rw [he] at h
  rw [integral_add (hp.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  linarith

theorem measure_angles (hI : FejesToth.I) : MeasureAngleBound := by
  intro d hd μ hμ ht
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
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (measure_tight hI hd μ hμ ht) h_pos.le) _

theorem measure_universal (hI : FejesToth.I) : MeasureUniversalBound := by
  intro d hd μ hμ
  apply probability_bound μ
  · intro x y
    rw [real_inner_comm]
  · intro x
    rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow, K, abs_one, arcsin_one]
    exact div_self h_pos.ne'
  · unfold Function.uncurry K
    fun_prop
  · intro k x
    rw [div_mul_eq_mul_div]
    exact universal hI hd (fun i => (x i : Space d)) (fun i => sphere_unit (x i))

end FejesToth.Angles
