import AngleSum.Checker.ChartDifferential

/-! Orthogonal corner. In a whole neighborhood of O, replace all three
arctangents with their signed spherical cosine rules before differentiating. -/
noncomputable section
namespace FejesToth.Charts
open Real Filter Topology

theorem Jet.congr {v w : ℝ → ℝ} {a b : ℝ} (hv : Jet v a b)
    (e : w =ᶠ[𝓝 0] v) : Jet w a b :=
  ⟨e.eq_of_nhds.trans hv.val,hv.der.congr_of_eventuallyEq e⟩

theorem Jet.side {v : ℝ → ℝ} {a : ℝ} (hv : Jet v 0 a) :
    Jet (fun t => h*(1-v t)) h (-h*a) := by
  apply ((Jet.const h).mul ((Jet.const 1).sub hv)).cast <;> ring

theorem Jet.sim {A B C : ℝ → ℝ} {a b c : ℝ}
    (ha : Jet A h (-h*a)) (hb : Jet B h (-h*b)) (hc : Jet C h (-h*c)) :
    Jet (fun t => Charts.sim (A t) (B t) (C t)) 0 a := by
  let R := fun t => (cos (A t)-cos (B t)*cos (C t))/(Real.sin (B t)*Real.sin (C t))
  have ea : cos h = 0 := cos_pi_div_two
  have eb : Real.sin h = 1 := sin_pi_div_two
  have er : R 0 = 0 := by simp [R,ha.val,hb.val,hc.val,ea,eb]
  have ed : HasDerivAt R (h*a) 0 := by
    have hd := (ha.der.cos.fun_sub (hb.der.cos.fun_mul hc.der.cos)).fun_div
      (hb.der.sin.fun_mul hc.der.sin) (by simp [hb.val,hc.val,eb])
    simpa [R,ha.val,hb.val,hc.val,ea,eb] using hd
  have hs := (hasDerivAt_arcsin (x := R 0) (by norm_num [er]) (by norm_num [er])).comp 0 ed
  refine ⟨show arcsin (R 0)/h = 0 by simp [er],?_⟩
  simpa only [Charts.sim,Function.comp_apply,er,zero_pow (by decide : 2 ≠ 0),sub_zero,sqrt_one,div_one,one_mul,
    mul_div_cancel_left₀ _ hpos.ne'] using! hs.div_const h

theorem o_angles {v : ℝ → Params} {a b c : ℝ} {neg : Bool}
    (ha : Jet (fun t => if neg then -(v t).a else (v t).a) 0 a)
    (hb : Jet (fun t => (v t).b) 0 b) (hc : Jet (fun t => (v t).c) 0 c)
    (hf : ∀ᶠ t in 𝓝 0, 0 < (v t).f) (hg : ∀ᶠ t in 𝓝 0, 0 < (v t).g)
    (hr : ∀ᶠ t in 𝓝 0, 0 < (v t).scale)
    (es : ∀ t, Sides (v t) (h*(1-(if neg then -(v t).a else (v t).a)))
      (h*(1-(v t).b)) (h*(1-(v t).c))) :
    Jet (fun t => (v t).toCh.t₀) 0 a ∧ Jet (fun t => (v t).toCh.t₁) 0 b ∧
    Jet (fun t => (v t).toCh.t₂) 0 c := by
  let A := fun t => h*(1-(if neg then -(v t).a else (v t).a))
  let B := fun t => h*(1-(v t).b)
  let C := fun t => h*(1-(v t).c)
  have near {u : ℝ → ℝ} {d : ℝ} (e : Jet u h d) :
      ∀ᶠ t in 𝓝 0, 3*h/4 < u t ∧ u t < 5*h/4 := by
    have et : Tendsto u (𝓝 0) (𝓝 h) := e.val ▸ e.der.continuousAt.tendsto
    exact et.eventually (Ioo_mem_nhds (by linarith [hpos]) (by linarith [hpos]))
  have he : ∀ᶠ t in 𝓝 0, (v t).toCh.t₀ = sim (A t) (B t) (C t) ∧
      (v t).toCh.t₁ = sim (B t) (A t) (C t) ∧ (v t).toCh.t₂ = sim (C t) (A t) (B t) := by
    filter_upwards [hf,hg,hr,near ha.side,near hb.side,near hc.side] with t f g r ea eb ec
    have e := angles_local (es t) (by linarith [hpos]) (by linarith [hpos])
      (by linarith [hpos]) (by linarith [hpos]) (by linarith [hpos]) (by linarith [hpos])
      (by linarith [show h = π/2 from rfl,pi_pos]) f g.le r
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  exact ⟨(ha.side.sim hb.side hc.side).congr (he.mono fun _ e => e.1),
    (hb.side.sim ha.side hc.side).congr (he.mono fun _ e => e.2.1),
    (hc.side.sim ha.side hb.side).congr (he.mono fun _ e => e.2.2)⟩

theorem jet_exists {v : ℝ → ℝ} {c : ℝ} (h : v 0 = c) (d : DifferentiableAt ℝ v 0) :
    ∃ b, Jet v c b := ⟨_,h,d.hasDerivAt⟩

set_option maxHeartbeats 600000 in
theorem orthogonal {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c e : ℝ}
    (hi : i < 2 ∨ i = 3) (hp : i = 3 → pos = false)
    (hx : Jet x 1 a) (hy : Jet y (if i = 3 then 1 else 0) b) (hz : Jet z c e)
    (hc : pos = false → i < 2 → c = 0) :
    Jet (fun t => slack i pos (chart i (x t) (y t) (z t))) 0 0 := by
  let v := fun t => params i (x t) (y t) (z t)
  have hi' : i < 4 := by omega
  have dx := hx.der.differentiableAt
  have dy := hy.der.differentiableAt
  have dz := hz.der.differentiableAt
  have ev : (v 0).a = 0 ∧ (v 0).b = 0 ∧ (v 0).c = 0 := by
    simp only [v,hx.val,hy.val]; interval_cases i <;> norm_num [params]; omega
  have dv : DifferentiableAt ℝ (fun t => (v t).a) 0 ∧
      DifferentiableAt ℝ (fun t => (v t).b) 0 ∧ DifferentiableAt ℝ (fun t => (v t).c) 0 := by
    unfold v; interval_cases i <;> norm_num [params] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨u,hu⟩ := jet_exists (v := fun t => (v t).a) ev.1 dv.1
  obtain ⟨r,hr⟩ := jet_exists (v := fun t => (v t).b) ev.2.1 dv.2.1
  obtain ⟨s,hs⟩ := jet_exists (v := fun t => (v t).c) ev.2.2 dv.2.2
  have hu' : Jet (fun t => if i == 3 then -(v t).a else (v t).a) 0
      (if pos then u else -u) := by
    apply (hu.sign (i == 3)).cast
    · simp
    by_cases h₃ : i = 3
    · simp [h₃,hp h₃]
    have h₂ : i < 2 := by omega
    cases pos
    · have h₀ : Jet (fun t => (v t).a) 0 0 := by
        have he := (Jet.const (1/2)).mul ((hx.mul hy).mul hz)
        have hh := hc rfl h₂
        unfold v; interval_cases i <;> norm_num [params,hh] at he ⊢ <;> exact he
      simp [h₃,hu.der.unique h₀.der]
    · simp [h₃]
  have hf : ∀ᶠ t in 𝓝 0, 0 < (v t).f := by
    change ∀ᶠ t in 𝓝 0, 0 < if i == 6 then z t else x t
    simpa [show i ≠ 6 by omega] using
      (hx.der.continuousAt.eventually (Ioi_mem_nhds (show 0 < x 0 by rw [hx.val]; norm_num)))
  have hg : ∀ᶠ t in 𝓝 0, 0 < (v t).g := by
    rcases hi with h₂|h₃
    · simp [v,params,h₂]
    · simpa [v,params,h₃] using
        (hy.der.continuousAt.eventually (Ioi_mem_nhds (show 0 < y 0 by simp [hy.val,h₃])))
  have hscale : ∀ᶠ t in 𝓝 0, 0 < (v t).scale := by simp [v,params,show i ≠ 6 by omega]
  obtain ⟨ht₀,ht₁,ht₂⟩ := o_angles (v := v) hu' hr hs hf hg hscale
    (fun t => sides (by omega : i < 7) (x t) (y t) (z t))
  exact atOrthogonal (V := fun t => (v t).toCh) hi' hu hr hs ht₀ ht₁ ht₂

end FejesToth.Charts
