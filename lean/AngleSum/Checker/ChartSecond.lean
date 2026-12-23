import AngleSum.Checker.ChartL

/-! Second-order cancellation at the triple line. Only products of
first-order differences need their quadratic coefficients. -/
noncomputable section
namespace FejesToth.Charts
open Real Filter Topology

def Second (v : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => v t / t^2) (𝓝[>] 0) (𝓝 a)

namespace Second
variable {u v : ℝ → ℝ} {a b : ℝ}

theorem add (hu : Second u a) (hv : Second v b) : Second (fun t => u t + v t) (a+b) := by
  unfold Second at *
  simpa only [add_div] using hu.add hv

theorem sub (hu : Second u a) (hv : Second v b) : Second (fun t => u t - v t) (a-b) := by
  unfold Second at *
  simpa only [sub_div] using hu.sub hv

theorem mul (hu : Second u a) (hv : ContinuousAt v 0) :
    Second (fun t => u t * v t) (a*v 0) := by
  unfold Second at *
  exact (hu.mul (hv.tendsto.mono_left nhdsWithin_le_nhds)).congr (fun t => by
    ring)

theorem congr (hu : Second u a) (he : ∀ t, u t = v t) (h : a = b) : Second v b :=
  funext he ▸ h ▸ hu

theorem product (hu : Jet u 0 a) (hv : Jet v 0 b) : Second (fun t => u t*v t) (a*b) := by
  have p {f : ℝ → ℝ} {d : ℝ} (hf : Jet f 0 d) :
      Tendsto (fun t => f t/t) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add,hf.val,sub_zero,smul_eq_mul,div_eq_inv_mul] using
      hf.der.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  exact ((p hu).mul (p hv)).congr (fun t => by ring)

theorem prod_zero (hu : Second u a) (hv : ContinuousAt v 0) (h : v 0 = 0) :
    Second (fun t => u t*v t) 0 := by simpa only [h,mul_zero] using hu.mul hv

theorem zero_mul (hu : Second u 0) (hv : ContinuousAt v 0) :
    Second (fun t => u t*v t) 0 := by simpa using hu.mul hv

end Second

theorem Q_diff (x y : ℝ) : Q x - Q y =
    (x-y)*(h*sinc (h*(x-y))*sin (h*(x+y))) := by
  rw [show (x-y)*(h*sinc (h*(x-y))*sin (h*(x+y))) =
    sin (h*(x-y))*sin (h*(x+y)) by rw [sinc_mul h (x-y)]; ring,
    mul_sub,mul_add,sin_sub,sin_add,Q,Q]
  linear_combination (sin (h*x))^2 * sin_sq_add_cos_sq (h*y) * (-1) +
    (sin (h*y))^2 * sin_sq_add_cos_sq (h*x)

theorem weight_diff {v w : ℝ → ℝ} (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (he : Second (fun t => v t-w t) 0) :
    Second (fun t => FejesToth.w (v t)-FejesToth.w (w t)) 0 := by
  have hq := he.zero_mul (v := fun t => h*sinc (h*(v t-w t))*sin (h*(v t+w t)))
    (by fun_prop)
  have hq' : Second (fun t => Q (v t)-Q (w t)) 0 := hq.congr (fun t => (Q_diff _ _).symm) rfl
  apply (he.zero_mul (v := fun _ => 6/5) continuousAt_const |>.sub
    (hq'.zero_mul (v := fun _ => 1/5) continuousAt_const)).congr
  · intro t
    unfold FejesToth.w J f lam D
    ring
  · ring

theorem pivot_diff (b c t s : ℝ) (ft : Bool) (es : sin (h*s) = s) (es' : s^2 = 1)
    (ep : (if ft then -s else s) = 1) :
    pivot b c t true false ft - pivot b c s true false ft =
    cos (h*t)*cos (h*t) *
      (u b*u c - (1/2+1/2*(w (1-c+b)+w (-(1-b-c)))-3/10*(D b+D c)) + lam*l b*l c)
    + l b*l c*(lam*((if ft then -t else t)-1))
    + 1/2*(w (1-c+b)-w (-(1-b-c)))*(3/4*(sin (h*t)-s)+1/4*(t-s)) := by
  simp only [pivot,Bool.false_eq_true,↓reduceIte,es,es',ep,← sq,cos_sq']
  ring

theorem second_pivot {b c T : ℝ → ℝ} {x y s z : ℝ} (ft : Bool)
    (hb : Jet b 1 x) (hc : Jet c 1 y) (ht : Jet T s z)
    (hs : s = if ft then -1 else 1) :
    Second (fun t => pivot (b t) (c t) (T t) true false ft - pivot (b t) (c t) s true false ft)
      (-3/10*y*z) := by
  have es : sin (h*s) = s := by rw [hs]; cases ft <;> simp [h]
  have es' : s^2 = 1 := by rw [hs]; cases ft <;> norm_num
  have ep : (if ft then -s else s) = 1 := by rw [hs]; cases ft <;> norm_num
  have ec : cos (h*s) = 0 := by rw [hs]; cases ft <;> simp [h]
  have hi := (Jet.const h).mul ht
  have hcos : Jet (fun t => cos (h*T t)) 0 _ :=
    ⟨by rw [ht.val,ec],hi.der.cos⟩
  have hs' : Jet (fun t => sin (h*T t)) s 0 :=
    hi.sin.cast es (by rw [ec,zero_mul])
  have hS := (((Jet.const 1).sub hc).add hb).weight
  have hP := (((Jet.const 1).sub hb).sub hc).neg.weight
  have ha := (((hb.upper.mul hc.upper).sub (((Jet.const (1/2)).add
    ((Jet.const (1/2)).mul (hS.add hP))).sub
    ((Jet.const (3/10)).mul (hb.delta.add hc.delta)))).add
    (((Jet.const lam).mul hb.lower).mul hc.lower))
  have ha₀ := (Second.product hcos hcos).prod_zero ha.der.continuousAt
    (ha.val.trans (by norm_num [u,l,w,J_one,D_one]))
  have hlb := hb.lower.cast (show l 1 = 0 by norm_num [l,J_one,D_one]) rfl
  have hlc := hc.lower.cast (show l 1 = 0 by norm_num [l,J_one,D_one]) rfl
  have hd := (Jet.const lam).mul ((ht.sign ft).sub (Jet.const 1))
  have hb₀ := (Second.product hlb hlc).prod_zero hd.der.continuousAt
    (hd.val.trans (by rw [ep]; ring))
  have hj := (Jet.const (1/2)).mul (hS.sub hP)
  have hk := ((Jet.const (3/4)).mul (hs'.sub (Jet.const s))).add
    ((Jet.const (1/4)).mul (ht.sub (Jet.const s)))
  have hj' := hj.cast (x := 0) (y := -6/5*y) (by norm_num)
    (by norm_num [Jet.dw,Jet.dJ,Jet.dD,h,lam,f]; ring)
  have hk' := hk.cast (x := 0) (y := z/4) (by ring) (by ring)
  apply ((ha₀.add hb₀).add (Second.product hj' hk')).congr
  · intro t; exact (pivot_diff _ _ _ _ _ es es' ep).symm
  · ring

end FejesToth.Charts
