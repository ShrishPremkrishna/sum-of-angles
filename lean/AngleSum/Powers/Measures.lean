import AngleSum.Powers.Finite
import AngleSum.Bounds.Measures
import Mathlib.MeasureTheory.Measure.Support

/-! The bound for Borel probability measures on the sphere, and its equality case. In the equality
case the scalar inequality is an equality almost everywhere, hence by continuity at every pair of
points of the support, so the support lies on the axes of an orthonormal basis. -/

noncomputable section
namespace FejesToth.Angles
open Real MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem continuous_power {p : ℝ} (hp : 7/6 ≤ p) :
    Continuous fun z : Sphere d × Sphere d => lineAngle (z.1 : Space d) (z.2 : Space d) ^ p := by
  refine Continuous.rpow_const ?_ fun _ => .inr (by linarith)
  unfold lineAngle
  fun_prop

theorem continuous_upper :
    Continuous fun z : Sphere d × Sphere d => upper (z.1 : Space d) (z.2 : Space d) := by
  unfold upper K
  fun_prop

section
variable (μ : Measure (Sphere d)) [IsProbabilityMeasure μ]

theorem integrable_pair {F : Sphere d × Sphere d → ℝ} (hF : Continuous F) :
    Integrable F (μ.prod μ) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_upper (hM : MeasureMixedBound) (hd : 0 < d) :
    ∫ z, upper (z.1 : Space d) (z.2 : Space d) ∂μ.prod μ ≤ 1 - 1/(d:ℝ) := by
  have hc : Continuous fun z : Sphere d × Sphere d =>
      3/5 * K ⟪(z.1 : Space d),(z.2 : Space d)⟫ + 2/5 * ⟪(z.1 : Space d),(z.2 : Space d)⟫^2 := by
    unfold K
    fun_prop
  have hi := integrable_pair μ hc
  unfold upper
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_prod _ hi]
  exact sub_le_sub_left (hM hd μ inferInstance) _

theorem power_le_upper_sphere {p : ℝ} (hp : 7/6 ≤ p) (x y : Sphere d) :
    lineAngle (x : Space d) (y : Space d) ^ p ≤ upper (x : Space d) (y : Space d) ∧
      (lineAngle (x : Space d) (y : Space d) ^ p = upper (x : Space d) (y : Space d) →
        SameLine (x : Space d) y ∨ ⟪(x : Space d),(y : Space d)⟫ = 0) :=
  power_le_upper hp (sphere_unit x) (sphere_unit y)

/-- If the integral of the power is as large as possible, any two points of the support are on
equal or perpendicular lines. -/
theorem support_lines (hM : MeasureMixedBound) (hd : 0 < d) {p : ℝ} (hp : 7/6 ≤ p)
    (heq : ∫ z, lineAngle (z.1 : Space d) (z.2 : Space d) ^ p ∂μ.prod μ = 1 - 1/(d:ℝ))
    {x y : Sphere d} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    SameLine (x : Space d) y ∨ ⟪(x : Space d),(y : Space d)⟫ = 0 := by
  have hP := integrable_pair μ (continuous_power (d := d) hp)
  have hU := integrable_pair μ (continuous_upper (d := d))
  have hle (z : Sphere d × Sphere d) := (power_le_upper_sphere hp z.1 z.2).1
  have hae := (integral_eq_iff_of_ae_le hP hU (.of_forall hle)).mp
    (le_antisymm (integral_mono hP hU hle) ((integral_upper μ hM hd).trans heq.ge))
  refine (power_le_upper_sphere hp x y).2 ?_
  by_contra hne
  have ho : IsOpen {z : Sphere d × Sphere d |
      lineAngle (z.1 : Space d) (z.2 : Space d) ^ p ≠ upper (z.1 : Space d) (z.2 : Space d)} :=
    isOpen_ne_fun (continuous_power hp) continuous_upper
  obtain ⟨U, hU', V, hV', hUV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (x := (x, y)) hne)
  have h0 : μ.prod μ (U ×ˢ V) = 0 := measure_mono_null hUV (ae_iff.mp hae)
  rw [Measure.prod_prod] at h0
  exact mul_ne_zero ((Measure.mem_support_iff_forall x).mp hx U hU').ne'
    ((Measure.mem_support_iff_forall y).mp hy V hV').ne' h0

variable (e : OrthonormalBasis (Fin d) ℝ (Space d))

theorem measurableSet_axis (k : Fin d) :
    MeasurableSet {x : Sphere d | SameLine (x : Space d) (e k)} := by
  have h : IsClosed {x : Sphere d | SameLine (x : Space d) (e k)} :=
    (isClosed_eq continuous_subtypeVal continuous_const).union
      (isClosed_eq continuous_subtypeVal continuous_const)
  exact h.measurableSet

theorem mark_indicator (k : Fin d) : (fun x : Sphere d => mark e k (x : Space d)) =
    {x : Sphere d | SameLine (x : Space d) (e k)}.indicator 1 := by
  classical
  funext x
  simp [mark, Set.indicator_apply]

theorem integrable_mark (k : Fin d) : Integrable (fun x : Sphere d => mark e k (x : Space d)) μ := by
  rw [mark_indicator]
  exact (integrable_const (1:ℝ)).indicator (measurableSet_axis e k)

omit [IsProbabilityMeasure μ] in
theorem integral_mark (k : Fin d) : ∫ x : Sphere d, mark e k (x : Space d) ∂μ =
    μ.real {x : Sphere d | SameLine (x : Space d) (e k)} := by
  rw [mark_indicator, integral_indicator_one (measurableSet_axis e k)]

/-- For a measure on the axes of an orthonormal basis the integral is explicit. -/
theorem integral_axes {p : ℝ} (hp : p ≠ 0)
    (he : ∀ᵐ x : Sphere d ∂μ, ∃ k, SameLine (x : Space d) (e k)) :
    ∫ z, lineAngle (z.1 : Space d) (z.2 : Space d) ^ p ∂μ.prod μ =
        1 - ∑ k, μ.real {x : Sphere d | SameLine (x : Space d) (e k)} ^ 2 ∧
      ∑ k, μ.real {x : Sphere d | SameLine (x : Space d) (e k)} = 1 := by
  constructor
  · have h : ∀ᵐ z ∂μ.prod μ, lineAngle (z.1 : Space d) (z.2 : Space d) ^ p =
        1 - ∑ k, mark e k (z.1 : Space d) * mark e k (z.2 : Space d) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
        Measure.quasiMeasurePreserving_snd.ae he] with z h1 h2
      exact power_axes e hp h1 h2
    have hi (k : Fin d) := (integrable_mark μ e k).mul_prod (integrable_mark μ e k)
    rw [integral_congr_ae h, integral_sub (integrable_const _) (integrable_finsetSum _ fun k _ => hi k),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ => hi k]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [integral_prod_mul (fun x : Sphere d => mark e k (x : Space d))
      (fun x : Sphere d => mark e k (x : Space d)), integral_mark, sq]
  · simp only [← integral_mark]
    rw [← integral_finsetSum _ fun k _ => integrable_mark μ e k,
      integral_congr_ae (he.mono fun x hx => sum_mark e hx), integral_const, probReal_univ, one_smul]

end

theorem measure_power_bound (hM : MeasureMixedBound) : MeasurePowerBound := by
  intro d p hd hp μ hμ
  have hP := integrable_pair μ (continuous_power (d := d) hp)
  rw [← integral_prod _ hP]
  exact (integral_mono hP (integrable_pair μ continuous_upper) fun z =>
    (power_le_upper_sphere hp z.1 z.2).1).trans (integral_upper μ hM hd)

theorem measure_power_equality (hM : MeasureMixedBound) : MeasurePowerEquality := by
  intro d p hd hp μ hμ
  have hp0 : p ≠ 0 := by linarith
  rw [← integral_prod _ (integrable_pair μ (continuous_power (d := d) hp))]
  have hreal (e : OrthonormalBasis (Fin d) ℝ (Space d)) (k : Fin d) :
      μ {x : Sphere d | SameLine (x : Space d) (e k)} = 1 / (d : ENNReal) ↔
        μ.real {x : Sphere d | SameLine (x : Space d) (e k)} = 1 / (d:ℝ) := by
    rw [measureReal_def, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by exact_mod_cast hd.ne'))]
    simp
  simp only [hreal]
  have key (e : OrthonormalBasis (Fin d) ℝ (Space d))
      (he : ∀ᵐ x : Sphere d ∂μ, ∃ k, SameLine (x : Space d) (e k)) :
      ∫ z, lineAngle (z.1 : Space d) (z.2 : Space d) ^ p ∂μ.prod μ = 1 - 1/(d:ℝ) ↔
        ∀ k, μ.real {x : Sphere d | SameLine (x : Space d) (e k)} = 1/(d:ℝ) := by
    obtain ⟨h1, h2⟩ := integral_axes μ e hp0 he
    have h3 := sum_sq_eq_iff hd _ h2
    rw [one_pow] at h3
    rw [← h3, h1, sub_right_inj]
  constructor
  · intro heq
    obtain ⟨e, he⟩ := exists_axes ((fun x : Sphere d => (x : Space d)) '' μ.support)
      (by rintro _ ⟨x, -, rfl⟩; exact sphere_unit x)
      (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact support_lines μ hM hd hp heq hx hy)
    refine ⟨e, (key e ?_).mp heq⟩
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact he x ⟨x, hx, rfl⟩
  · rintro ⟨e, h⟩
    refine (key e ?_).mpr h
    have hU : μ.real (⋃ k, {x : Sphere d | SameLine (x : Space d) (e k)}) = 1 := by
      rw [measureReal_iUnion_fintype
        (fun k l hkl => Set.disjoint_left.mpr fun x hk hl => hkl (axis_unique e hk hl))
        (measurableSet_axis e)]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by exact_mod_cast hd.ne')
    have h' : μ (⋃ k, {x : Sphere d | SameLine (x : Space d) (e k)}) = 1 := by
      rw [← ENNReal.toReal_eq_one_iff]
      exact hU
    filter_upwards [(prob_compl_eq_zero_iff (.iUnion (measurableSet_axis e))).mpr h'] with x hx
    simpa using hx

end FejesToth.Angles
