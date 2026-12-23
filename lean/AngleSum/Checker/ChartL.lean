import AngleSum.Checker.ChartSlope

/-! The L corner. Differentiability of the first two projected
similarities suffices. The third one has the same differential as c. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem sqrt_four_sq {v : ℝ} (hv : 0 ≤ v) : √(4*(v*v)) = 2*v := by
  rw [show 4*(v*v) = (2*v)^2 by ring,sqrt_sq (by positivity)]

theorem repeated_angles {w : ℝ → Ch} {k q : ℝ} (hw : Smooth w)
    (hp : (w 0).p = h⁻¹) (hs : (w 0).s = h⁻¹)
    (hq : (w 0).q = q) (hh : (w 0).H = q) (hq' : 0 < q)
    (hf : Jet (fun t => (w t).f) 0 k) (hg : (w 0).g = 1) :
    (∃ a, Jet (fun t => (w t).t₀) 0 a) ∧ (∃ b, Jet (fun t => (w t).t₁) 0 b) ∧
      Jet (fun t => (w t).t₂) 1 (-2*k*q) := by
  have he := hpos
  have hpq : 0 < (w 0).p*(w 0).q := by rw [hp,hq]; positivity
  have hsq : 0 < (w 0).s*(w 0).q := by rw [hs,hq]; positivity
  have hsp : 0 < (w 0).s*(w 0).p := by rw [hs,hp]; positivity
  obtain ⟨a,ha⟩ := slope_equal hw.g (hw.s.fun_mul hw.H) (hw.p.fun_mul hw.q)
    hpq (by rw [hp,hq,hs,hh]) hg
  obtain ⟨b,hb⟩ := slope_equal hw.g (hw.p.fun_mul hw.H) (hw.s.fun_mul hw.q)
    hsq (by rw [hp,hq,hs,hh]) hg
  have hj : Jet (fun t => (w t).g) 1 _ := ⟨hg,hw.g.hasDerivAt⟩
  have hfg := (hf.mul hj).cast (show (0:ℝ)*1 = 0 by ring) (show k*1+0*_ = k by ring)
  refine ⟨⟨-a,ha.neg.cast (by ring) rfl⟩,⟨b,hb⟩,?_⟩
  apply (slope_at_zero hfg (hw.q.fun_mul hw.H).continuousAt
    (hw.s.fun_mul hw.p).continuousAt hsp).cast rfl
  rw [hq,hh,hs,hp,sqrt_four_sq hq'.le,sqrt_four_sq (by positivity)]
  have := pi_pos
  unfold h
  field_simp
  ring

theorem repeated {i : ℕ} {pos : Bool} {v : ℝ → Params} {a k q : ℝ}
    (hi : i < 6) (hi' : i ≠ 3) (hv : Regular v)
    (ha : Jet (fun t => (v t).a) 0 a) (hb : Jet (fun t => (v t).b) 0 a)
    (hc : Jet (fun t => (v t).c) 1 (-2*k*q))
    (hp : (v 0).P = 1) (hq : (v 0).Q = q) (hh : (v 0).H = q) (hq' : 0 < q)
    (hf : Jet (fun t => (v t).f) 0 k) (hg : (v 0).g = 1) (hr : (v 0).scale = 1) :
    Jet (fun t => slack i pos (v t).toCh) 0 0 := by
  have e : sinc h = h⁻¹ := by
    rw [sinc_of_ne_zero hpos.ne',show sin h = 1 from sin_pi_div_two,one_div]
  have h₀ : (v 0).f = 0 := hf.val
  obtain ⟨⟨s,hs⟩,⟨r,hr'⟩,ht⟩ := repeated_angles hv.smooth
    (by simp [Params.toCh,hp,hr,e]) (by simp [Params.toCh,Params.s,hp,h₀,hr,e])
    (by simp [Params.toCh,hq,h₀]) (by simp [Params.toCh,hh,h₀]) hq' hf hg
  exact atRepeated (V := fun t => (v t).toCh) hi hi' ha hb hc hs hr' ht

theorem repeated01 {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c r : ℝ}
    (hi : i < 2) (hx : Jet x 0 a) (hy : Jet y r b) (hz : Jet z 1 c) (hr : r ≤ 1) :
    Jet (fun t => slack i pos (chart i (x t) (y t) (z t))) 0 0 := by
  have hv := regular i (by omega) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have ha := (Jet.const (1/2)).mul ((hx.mul hy).mul hz)
  have hb := ha.add ((Jet.const (1/2)).mul ((hx.mul hy).mul ((Jet.const 1).sub hz)))
  have hc := hb.add ((Jet.const 1).sub hx)
  apply repeated (a := a*r/2) (k := a) (q := 1/2-1/4*r)
    (by omega) (by omega) hv
  all_goals interval_cases i <;> norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | linarith | apply ha.cast <;> ring |
    apply hb.cast <;> ring | apply hc.cast <;> ring

theorem repeated4 {pos : Bool} {x y z : ℝ → ℝ} {a b c r : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 1 b) (hz : Jet z r c) :
    Jet (fun t => slack 4 pos (chart 4 (x t) (y t) (z t))) 0 0 := by
  have hv := regular 4 (by decide) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have he := hx.mul ((Jet.const 1).sub hy.sq)
  have hu := he.mul hz
  have hm := he.mul ((Jet.const 1).sub hz)
  have ha := ((Jet.const (1/3)).mul hu).add ((Jet.const (1/2)).mul (hx.mul hy.sq))
  have hb := (ha.add ((Jet.const (1/3)).mul hu)).add ((Jet.const (1/2)).mul hm)
  have hc := hb.add ((Jet.const 1).sub hx)
  apply repeated (a := a/2) (k := a) (q := 1/4) (by decide) (by decide) hv
  all_goals norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | apply ha.cast <;> ring | apply hb.cast <;> ring |
    apply hc.cast <;> ring

theorem repeated5 {pos : Bool} {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 1 b) (hz : Jet z 0 c) :
    Jet (fun t => slack 5 pos (chart 5 (x t) (y t) (z t))) 0 0 := by
  have hv := regular 5 (by decide) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have hu := hx.mul ((Jet.const 1).sub hy.sq)
  have hl := ((Jet.const 1).sub hx).mul ((Jet.const 1).sub hz)
  have hv' := ((Jet.const 1).sub hx).mul hz
  have ha := ((Jet.const (1/3)).mul hu).add
    ((Jet.const (1/2)).mul ((hx.mul hy.sq).add hv'))
  have hb := ha.add ((Jet.const (1/3)).mul hu)
  have hc := (hb.add hl).add ((Jet.const (1/2)).mul hv')
  apply repeated (a := (a+c)/2) (k := a) (q := 1/4) (by decide) (by decide) hv
  all_goals norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | apply ha.cast <;> ring | apply hb.cast <;> ring |
    apply hc.cast <;> ring

end FejesToth.Charts
