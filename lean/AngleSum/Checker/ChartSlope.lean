import AngleSum.Checker.ChartO

/-! Regularity and the first-order term of a slope with vanishing
exterior factor. The two radicands need only have positive values here. -/
noncomputable section
namespace FejesToth.Charts
open Real Filter Topology

@[local fun_prop] theorem diff_sinc : Differentiable ℝ Real.sinc := by
  have e : Enclosure.scD true 0 = Real.sinc :=
    funext fun x => Enclosure.scValue true x
  rw [← e]
  exact fun x => (Enclosure.scFamily true 0 x).differentiableAt

theorem slope_at_zero {u a b : ℝ → ℝ} {k : ℝ} (hu : Jet u 0 k)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (h : 0 < b 0) :
    Jet (fun t => slope (u t) (a t) (b t)) 1
      (-(4/π)*(k*√(4*a 0)*(√(4*b 0))⁻¹)) := by
  let v := fun t => √(4*a t)*(√(4*b t))⁻¹
  have hv : ContinuousAt v 0 := by unfold v; fun_prop (disch := positivity)
  have hd : HasDerivAt (fun t => u t * √(4*a t)*(√(4*b t))⁻¹) (k*v 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he := hu.der.tendsto_slope_zero.mul (hv.tendsto.mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    simpa only [v,zero_add,hu.val,sub_zero,smul_eq_mul,zero_mul,mul_assoc] using he
  refine ⟨by simp [slope,hu.val],?_⟩
  have e := (hd.arctan.const_mul (4/π)).const_sub 1
  simpa only [slope,v,hu.val,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,div_one,
    one_mul,mul_assoc,neg_mul] using! e

@[local fun_prop] theorem diff_arctan : Differentiable ℝ Real.arctan :=
  fun x => (hasDerivAt_arctan x).differentiableAt

theorem slope_equal {g a b : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (h : 0 < b 0) (e : a 0 = b 0) (eg : g 0 = 1) :
    ∃ d, Jet (fun t => slope (g t) (a t) (b t)) 0 d := by
  apply jet_exists
  · have he := pi_pos
    rw [slope,e,eg,one_mul,mul_inv_cancel₀ (by positivity),arctan_one]
    field_simp
    ring
  · have hh : 0 < a 0 := e.symm ▸ h
    unfold slope
    fun_prop (disch := positivity)

structure Regular (v : ℝ → Params) : Prop where
  P : DifferentiableAt ℝ (fun t => (v t).P) 0
  Q : DifferentiableAt ℝ (fun t => (v t).Q) 0
  H : DifferentiableAt ℝ (fun t => (v t).H) 0
  f : DifferentiableAt ℝ (fun t => (v t).f) 0
  g : DifferentiableAt ℝ (fun t => (v t).g) 0
  scale : DifferentiableAt ℝ (fun t => (v t).scale) 0

structure Smooth (w : ℝ → Ch) : Prop where
  p : DifferentiableAt ℝ (fun t => (w t).p) 0
  q : DifferentiableAt ℝ (fun t => (w t).q) 0
  H : DifferentiableAt ℝ (fun t => (w t).H) 0
  s : DifferentiableAt ℝ (fun t => (w t).s) 0
  f : DifferentiableAt ℝ (fun t => (w t).f) 0
  g : DifferentiableAt ℝ (fun t => (w t).g) 0

theorem Regular.smooth {v : ℝ → Params} (hv : Regular v) :
    Smooth (fun t => (v t).toCh) := by
  obtain ⟨hp,hq,hh,hf,hg,hr⟩ := hv
  constructor <;> simp only [Params.toCh,Params.s] <;> fun_prop

set_option maxHeartbeats 800000 in
theorem regular (i : ℕ) (hi : i < 7) {x y z : ℝ → ℝ} (hx : DifferentiableAt ℝ x 0)
    (hy : DifferentiableAt ℝ y 0) (hz : DifferentiableAt ℝ z 0) :
    Regular (fun t => params i (x t) (y t) (z t)) := by
  interval_cases i <;> constructor <;> norm_num [params] <;> fun_prop

end FejesToth.Charts
