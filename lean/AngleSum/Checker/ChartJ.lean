import AngleSum.Checker.ChartSecond

/-! The J corner of chart 6 on the negative branch. The projected
similarity derivatives have ratio 2 : -1 : -1 while b and c have the
same differential. Their three quadratic corrections therefore cancel. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem triple_cancel {v : ℝ → Ch} {a b k : ℝ}
    (ha : Jet (fun t => (v t).a) 1 a) (hb : Jet (fun t => (v t).b) 1 b)
    (hc : Jet (fun t => (v t).c) 1 b)
    (he : Second (fun t => (v t).b+(v t).c-1-(v t).a) 0)
    (ht : Jet (fun t => (v t).t₀) (-1) (-2*k))
    (hu : Jet (fun t => (v t).t₁) 1 k) (hw : Jet (fun t => (v t).t₂) 1 k) :
    Second (fun t => slack 6 false (v t)) 0 := by
  have h₀ := second_pivot true hb hc ht rfl
  have h₁ := second_pivot false ha hc hu rfl
  have h₂ := second_pivot false ha hb hw rfl
  have e₀ := weight_diff ha.der.continuousAt
    ((((Jet.const 1).sub hb).sub hc).neg.der.continuousAt)
    ((he.zero_mul (v := fun _ => -1) continuousAt_const).congr (by intro t; ring) rfl)
  have e₁ := weight_diff hb.der.continuousAt
    (((Jet.const 1).sub hc).add ha).der.continuousAt (he.congr (by intro t; ring) rfl)
  have e₂ := weight_diff hc.der.continuousAt
    (((Jet.const 1).sub hb).add ha).der.continuousAt (he.congr (by intro t; ring) rfl)
  apply (((((e₀.add e₁).add e₂).sub h₀).sub h₁).sub h₂).congr
  · intro t
    norm_num [slack,pivot_minus,pivot_plus]
    unfold w f
    ring
  · ring

theorem triple_angles {w : ℝ → Ch} {k : ℝ} (hw : Smooth w)
    (hp : (w 0).p = 1/3) (hs : (w 0).s = 2/3)
    (hq : (w 0).q = 1/3) (hh : (w 0).H = 1/4)
    (hf : (w 0).f = 1) (hg : Jet (fun t => (w t).g) 0 k) :
    ∃ u, Jet (fun t => (w t).t₀) (-1) (-2*u) ∧ Jet (fun t => (w t).t₁) 1 u ∧
      Jet (fun t => (w t).t₂) 1 u := by
  have hpq : 0 < (w 0).p*(w 0).q := by norm_num [hp,hq]
  have hsq : 0 < (w 0).s*(w 0).q := by norm_num [hs,hq]
  have hsp : 0 < (w 0).s*(w 0).p := by norm_num [hs,hp]
  have hj : Jet (fun t => (w t).f) 1 _ := ⟨hf,hw.f.hasDerivAt⟩
  have hfg := (hj.mul hg).cast (show (1:ℝ)*0 = 0 by ring) (show _*0+1*k = k by ring)
  have ht := slope_at_zero hg (hw.s.fun_mul hw.H).continuousAt
    (hw.p.fun_mul hw.q).continuousAt hpq
  have hu := slope_at_zero hg (hw.p.fun_mul hw.H).continuousAt
    (hw.s.fun_mul hw.q).continuousAt hsq
  have hv := slope_at_zero hfg (hw.q.fun_mul hw.H).continuousAt
    (hw.s.fun_mul hw.p).continuousAt hsp
  refine ⟨_,?_,hu,?_⟩
  · apply ht.neg.cast rfl
    rw [hp,hq,hh,hs]
    rw [show 4*((2:ℝ)/3*(1/4)) = 2*(4*(1/3*(1/4))) by ring,
      show 4*((2:ℝ)/3*(1/3)) = 2*(4*(1/3*(1/3))) by ring,
      sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_inv_rev,show (√2)⁻¹ = √2/2 by
      field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    ring
  · apply hv.cast rfl
    rw [hp,hq]

theorem triple {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 0 b) (hz : Jet z 1 c) :
    Second (fun t => slack 6 false (chart 6 (x t) (y t) (z t))) 0 := by
  let v := fun t => chart 6 (x t) (y t) (z t)
  have hv := (regular 6 (by decide) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt).smooth
  have hg : Jet (fun t => (v t).g) 0 b := hy
  obtain ⟨k,ht,hu,hw⟩ := triple_angles (w := v) hv (by
    norm_num [v,chart,params,Params.toCh,hx.val,hy.val,hz.val])
    (by norm_num [v,chart,params,Params.toCh,Params.s,hx.val,hy.val,hz.val])
    (by norm_num [v,chart,params,Params.toCh,hx.val,hy.val,hz.val])
    (by norm_num [v,chart,params,Params.toCh,hx.val,hy.val,hz.val]) hz.val hg
  have U := (hx.mul ((Jet.const 1).sub hy.sq)).mul hz
  have D := (hx.mul hy.sq).mul hz
  have V := hx.mul ((Jet.const 1).sub hz)
  have A := ((((Jet.const (1/3)).mul U).add ((Jet.const (1/2)).mul (D.add V))).add
    ((Jet.const 1).sub hx))
  have B := A.add ((Jet.const (1/3)).mul U)
  have C := B.add ((Jet.const (1/2)).mul V)
  apply triple_cancel (v := v) (a := -2*a/3) (b := -a/3) _ _ _ _ ht hu hw
  · norm_num [v,chart,Params.toCh,params]
    apply A.cast <;> ring
  · norm_num [v,chart,Params.toCh,params]
    apply B.cast <;> ring
  · norm_num [v,chart,Params.toCh,params]
    apply C.cast <;> ring
  · have h := ((hx.mul hz).mul (Jet.const (-1/2)))
    apply ((Second.product hy hy).prod_zero h.der.continuousAt (h.val.trans (by ring))).congr _ rfl
    intro t
    norm_num [v,chart,Params.toCh,params]
    ring

end FejesToth.Charts
