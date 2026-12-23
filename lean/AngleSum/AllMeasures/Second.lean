import AngleSum.AllMeasures.Differential
import AngleSum.Checker.ChartJ

/-! The surviving quadratic coefficients at J are all multiples of
(1+f) rho, hence they cancel in exactly the same ratio at both ends. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real Filter Topology FejesToth.Charts

theorem weight_second (p : Endpt) {v w : ℝ → ℝ} (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (he : Second (fun t => v t-w t) 0) :
    Second (fun t => weight p.f (v t)-weight p.f (w t)) 0 := by
  have hq := he.zero_mul (v := fun t => h*sinc (h*(v t-w t))*sin (h*(v t+w t)))
    (by fun_prop)
  have hq' : Second (fun t => Q (v t)-Q (w t)) 0 := hq.congr (fun t => (Q_diff _ _).symm) rfl
  apply (he.zero_mul (v := fun _ => (1+p.f)) continuousAt_const |>.sub
    (hq'.zero_mul (v := fun _ => p.f) continuousAt_const)).congr
  · intro t
    unfold weight D
    ring
  · ring

theorem branch_diff (p : Endpt) (b c t s : ℝ) (ft : Bool) (es : sin (h*s) = s) (es' : s^2 = 1)
    (ep : (if ft then -s else s) = 1) :
    analytic p b c t true false ft - analytic p b c s true false ft =
    cos (h*t)*cos (h*t) *
      (base p b c - (1/2+1/2*(weight p.f (1-c+b)+weight p.f (-(1-b-c)))-1/2*p.f*(D b+D c)) + (1-p.g)*ell b*ell c)
    + ell b*ell c*((1-p.g)*((if ft then -t else t)-1))
    + 1/2*(weight p.f (1-c+b)-weight p.f (-(1-b-c)))*((1-p.rho)*(sin (h*t)-s)+p.rho*(t-s)) := by
  simp only [analytic,Bool.false_eq_true,↓reduceIte,es,es',ep,← sq,cos_sq']
  ring

theorem second_branch (p : Endpt) {b c T : ℝ → ℝ} {x y s z : ℝ} (ft : Bool)
    (hb : Jet b 1 x) (hc : Jet c 1 y) (ht : Jet T s z)
    (hs : s = if ft then -1 else 1) :
    Second (fun t => analytic p (b t) (c t) (T t) true false ft - analytic p (b t) (c t) s true false ft)
      (-(1+p.f)*p.rho*y*z) := by
  have es : sin (h*s) = s := by rw [hs]; cases ft <;> simp [h]
  have es' : s^2 = 1 := by rw [hs]; cases ft <;> norm_num
  have ep : (if ft then -s else s) = 1 := by rw [hs]; cases ft <;> norm_num
  have ec : cos (h*s) = 0 := by rw [hs]; cases ft <;> simp [h]
  have hi := (Jet.const h).mul ht
  have hcos : Jet (fun t => cos (h*T t)) 0 _ :=
    ⟨by rw [ht.val,ec],hi.der.cos⟩
  have hs' : Jet (fun t => sin (h*T t)) s 0 :=
    hi.sin.cast es (by rw [ec,zero_mul])
  have hS := weight_jet p (((Jet.const 1).sub hc).add hb)
  have hP := weight_jet p (((Jet.const 1).sub hb).sub hc).neg
  have ha := (((base_jet p hb hc).sub (((Jet.const (1/2)).add
    ((Jet.const (1/2)).mul (hS.add hP))).sub
    ((Jet.const (1/2*p.f)).mul (hb.delta.add hc.delta)))).add
    (((Jet.const (1-p.g)).mul (ell_jet hb)).mul (ell_jet hc)))
  have ha₀ := (Second.product hcos hcos).prod_zero ha.der.continuousAt
    (ha.val.trans (by norm_num [base,ell,weight,D_one]))
  have hlb := (ell_jet hb).cast (show ell 1 = 0 by norm_num [ell,D_one]) rfl
  have hlc := (ell_jet hc).cast (show ell 1 = 0 by norm_num [ell,D_one]) rfl
  have hd := (Jet.const (1-p.g)).mul ((ht.sign ft).sub (Jet.const 1))
  have hb₀ := (Second.product hlb hlc).prod_zero hd.der.continuousAt
    (hd.val.trans (by rw [ep]; ring))
  have hj := (Jet.const (1/2)).mul (hS.sub hP)
  have hk := ((Jet.const (1-p.rho)).mul (hs'.sub (Jet.const s))).add
    ((Jet.const p.rho).mul (ht.sub (Jet.const s)))
  have hj' := hj.cast (x := 0) (y := -(1+p.f)*y) (by norm_num)
    (by norm_num [dw,Jet.dD,h]; ring)
  have hk' := hk.cast (x := 0) (y := p.rho*z) (by ring) (by ring)
  apply ((ha₀.add hb₀).add (Second.product hj' hk')).congr
  · intro t; exact (branch_diff p _ _ _ _ _ es es' ep).symm
  · ring

theorem triple_cancel_gap (p : Endpt) {v : ℝ → Ch} {a b k : ℝ}
    (ha : Jet (fun t => (v t).a) 1 a) (hb : Jet (fun t => (v t).b) 1 b)
    (hc : Jet (fun t => (v t).c) 1 b)
    (he : Second (fun t => (v t).b+(v t).c-1-(v t).a) 0)
    (ht : Jet (fun t => (v t).t₀) (-1) (-2*k))
    (hu : Jet (fun t => (v t).t₁) 1 k) (hw : Jet (fun t => (v t).t₂) 1 k) :
    Second (fun t => gap p 6 false (v t)) 0 := by
  have h₀ := second_branch p true hb hc ht rfl
  have h₁ := second_branch p false ha hc hu rfl
  have h₂ := second_branch p false ha hb hw rfl
  have e₀ := weight_second p ha.der.continuousAt
    ((((Jet.const 1).sub hb).sub hc).neg.der.continuousAt)
    ((he.zero_mul (v := fun _ => -1) continuousAt_const).congr (by intro t; ring) rfl)
  have e₁ := weight_second p hb.der.continuousAt
    (((Jet.const 1).sub hc).add ha).der.continuousAt (he.congr (by intro t; ring) rfl)
  have e₂ := weight_second p hc.der.continuousAt
    (((Jet.const 1).sub hb).add ha).der.continuousAt (he.congr (by intro t; ring) rfl)
  apply (((((e₀.add e₁).add e₂).sub h₀).sub h₁).sub h₂).congr
  · intro t
    norm_num [gap,branch_minus,branch_plus]
    unfold weight
    ring
  · ring

theorem triple_corner (p : Endpt) {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 0 b) (hz : Jet z 1 c) :
    Second (fun t => gap p 6 false (chart 6 (x t) (y t) (z t))) 0 := by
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
  apply triple_cancel_gap p (v := v) (a := -2*a/3) (b := -a/3) _ _ _ _ ht hu hw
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

end FejesToth.AllMeasures.Verify
