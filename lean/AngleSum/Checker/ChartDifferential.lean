import AngleSum.Checker.ChartFaces
import AngleSum.Checker.TrigSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! First differentials on arbitrary one-dimensional rays through a chart.
Keep the value and derivative together to simplify the endpoint formulas. -/
noncomputable section
namespace FejesToth.Charts
open Real Filter Topology

structure Jet (v : ℝ → ℝ) (a b : ℝ) : Prop where
  val : v 0 = a
  der : HasDerivAt v b 0

namespace Jet
variable {v w : ℝ → ℝ} {a b c d : ℝ}

theorem cast (hv : Jet v a b) {x y : ℝ} (hx : a = x) (hy : b = y) : Jet v x y :=
  hx ▸ hy ▸ hv

theorem const (a : ℝ) : Jet (fun _ => a) a 0 := ⟨rfl,hasDerivAt_const _ _⟩
theorem id : Jet (fun x => x) 0 1 := ⟨rfl,hasDerivAt_id' _⟩

theorem add (hv : Jet v a b) (hw : Jet w c d) :
    Jet (fun t => v t+w t) (a+c) (b+d) :=
  ⟨congrArg₂ (· + ·) hv.val hw.val,hv.der.fun_add hw.der⟩

theorem sub (hv : Jet v a b) (hw : Jet w c d) :
    Jet (fun t => v t-w t) (a-c) (b-d) :=
  ⟨congrArg₂ (· - ·) hv.val hw.val,hv.der.fun_sub hw.der⟩

theorem neg (hv : Jet v a b) : Jet (fun t => -v t) (-a) (-b) :=
  ⟨congrArg Neg.neg hv.val,hv.der.neg⟩

theorem mul (hv : Jet v a b) (hw : Jet w c d) :
    Jet (fun t => v t*w t) (a*c) (b*c+a*d) :=
  ⟨congrArg₂ (· * ·) hv.val hw.val,by simpa only [hv.val,hw.val] using hv.der.fun_mul hw.der⟩

theorem sq (hv : Jet v a b) : Jet (fun t => v t^2) (a^2) (2*a*b) :=
  ⟨by simp [hv.val],by simpa [hv.val] using hv.der.fun_pow 2⟩

theorem divC (hv : Jet v a b) (k : ℝ) : Jet (fun t => v t/k) (a/k) (b/k) :=
  ⟨by simp [hv.val],hv.der.div_const _⟩

theorem sin (hv : Jet v a b) : Jet (fun t => Real.sin (v t)) (Real.sin a) (cos a*b) :=
  ⟨by simp [hv.val],by simpa only [hv.val] using hv.der.sin⟩

theorem sign (hv : Jet v a b) (e : Bool) :
    Jet (fun t => if e then -v t else v t) (if e then -a else a) (if e then -b else b) := by
  cases e
  · exact hv
  · exact hv.neg

theorem delta (hv : Jet v a b) : Jet (fun t => D (v t)) (D a)
    (b-2*Real.sin (h*a)*(cos (h*a)*(0*a+h*b))) :=
  hv.sub (((const h).mul hv).sin.sq)

theorem target (hv : Jet v a b) (he : a = 0 ∨ a = 1) :
    Jet (fun t => J (v t)) a (3/5*b) := by
  apply (( ((const h).mul hv).sin.sq).add ((const lam).mul hv.delta)).cast
  all_goals rcases he with rfl|rfl <;> norm_num [h,lam,D_one,D_zero]

theorem lim (hv : Jet v 0 0) : Tendsto (fun t => v t/t) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_add,hv.val,sub_zero,smul_eq_mul,div_eq_inv_mul] using
    hv.der.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)

def dD (a b : ℝ) := b-2*Real.sin (h*a)*(cos (h*a)*(0*a+h*b))
def dJ (a b : ℝ) := 2*Real.sin (h*a)*(cos (h*a)*(0*a+h*b)) + (0*D a+lam*dD a b)
def du (a b : ℝ) := dJ a b + (0*D a+f*dD a b)/2
def dl (a b : ℝ) := 0-dJ a b - (0*D a+3*f*dD a b)/2
def dw (a b : ℝ) := dJ a b - 0 + (0*D a+f*dD a b)

theorem j (hv : Jet v a b) : Jet (fun t => J (v t)) (J a) (dJ a b) :=
  (((const h).mul hv).sin.sq).add ((const lam).mul hv.delta)

theorem upper (hv : Jet v a b) : Jet (fun t => u (v t)) (u a) (du a b) :=
  hv.j.add (((const f).mul hv.delta).divC 2)

theorem lower (hv : Jet v a b) : Jet (fun t => l (v t)) (l a) (dl a b) :=
  ((const 1).sub hv.j).sub (((const (3*f)).mul hv.delta).divC 2)

theorem weight (hv : Jet v a b) :
    Jet (fun t => FejesToth.w (v t)) (FejesToth.w a) (dw a b) :=
  (hv.j.sub (const (1/2))).add ((const f).mul hv.delta)

def dPivot (b c t x y z : ℝ) (fp fo ft : Bool) : ℝ :=
  let S := FejesToth.w (1-c+b)
  let S' := dw (1-c+b) (0-y+x)
  let P := FejesToth.w (if fp then -(1-b-c) else 1-b-c)
  let P' := dw (if fp then -(1-b-c) else 1-b-c) (if fp then -(0-x-y) else 0-x-y)
  let r := Real.sin (h*t)
  let r' := cos (h*t)*(0*t+h*z)
  let q := r^2
  let q' := 2*r*r'
  let C := 1/2*(S-P)
  let C' := 0*(S-P)+1/2*(S'-P')
  (0-q')*(u b*u c)+(1-q)*(du b x*u c+u b*du c y) +
    (q'*(1/2+1/2*(S+P)-3/10*(D b+D c))+
      q*(0+(0*(S+P)+1/2*(S'+P'))-(0*(D b+D c)+3/10*(dD b x+dD c y)))) +
    (((0*l b+lam*dl b x)*l c+lam*l b*dl c y)*((if ft then -t else t)-q) +
      lam*l b*l c*((if ft then -z else z)-q')) +
    ((if fo then -C' else C')*(3/4*r+1/4*t)+(if fo then -C else C)*
      (0*r+3/4*r'+(0*t+1/4*z)))

theorem pivotJet {T : ℝ → ℝ} {r s : ℝ} (hv : Jet v a b) (hw : Jet w c d)
    (ht : Jet T r s) (fp fo ft : Bool) :
    Jet (fun t => pivot (v t) (w t) (T t) fp fo ft) (pivot a c r fp fo ft)
      (dPivot a c r b d s fp fo ft) := by
  have hS := (((const 1).sub hw).add hv).weight
  have hP := ((((const 1).sub hv).sub hw).sign fp).weight
  have hr := ((const h).mul ht).sin
  have hC := (const (1/2)).mul (hS.sub hP)
  have hq := hr.sq
  exact (((((const 1).sub hq).mul (hv.upper.mul hw.upper)).add
    (hq.mul (((const (1/2)).add ((const (1/2)).mul (hS.add hP))).sub
      ((const (3/10)).mul (hv.delta.add hw.delta))))).add
    ((((const lam).mul hv.lower).mul hw.lower).mul ((ht.sign ft).sub hq))).add
    ((hC.sign fo).mul (((const (3/4)).mul hr).add ((const (1/4)).mul ht)))

theorem atO {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 0 d)
    (ht : Jet T 0 s) (fo ft : Bool) :
    Jet (fun t => pivot (v t) (w t) (T t) false fo ft) 0
      (3/5*(if ft then -s else s)) := by
  apply (hv.pivotJet hw ht false fo ft).cast
  · exact pivot_transverse _ _ _ _
  · norm_num [dPivot,du,dl,dJ,dD,dw,l,u,lam,J_zero,D_zero,ite_self]

theorem atL {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 1 d)
    (ht : Jet T 0 s) (fp ft : Bool) :
    Jet (fun t => pivot (v t) (w t) (T t) fp false ft) 0 (9/10*b) := by
  apply (hv.pivotJet hw ht fp false ft).cast
  · exact pivot_transverse _ _ _ _
  · norm_num [dPivot,du,dl,dJ,dD,dw,l,u,lam,f,J_zero,D_zero,J_one,D_one]
    ring

theorem atLlast {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 0 b)
    (ht : Jet T 1 s) :
    Jet (fun t => pivot (v t) (w t) (T t) false false false) 1
      (-3/5*b+3/5*s) := by
  apply (hv.pivotJet hw ht false false false).cast
  · rw [pivot_plus]; norm_num [FejesToth.w,J_one,D_one,D_zero]
  · norm_num [dPivot,du,dl,dJ,dD,dw,l,u,lam,f,J_zero,D_zero,J_one,D_one,h]
    ring

end Jet

theorem atOrthogonal {V : ℝ → Ch} {a b c : ℝ} {i : ℕ} {pos : Bool}
    (hi : i < 4) (ha : Jet (fun t => (V t).a) 0 a)
    (hb : Jet (fun t => (V t).b) 0 b) (hc : Jet (fun t => (V t).c) 0 c)
    (ht : Jet (fun t => (V t).t₀) 0 (if pos then a else -a))
    (hu : Jet (fun t => (V t).t₁) 0 b) (hv : Jet (fun t => (V t).t₂) 0 c) :
    Jet (fun t => slack i pos (V t)) 0 0 := by
  have e := (((((ha.target (Or.inl rfl)).add (hb.target (Or.inl rfl))).add
    (hc.target (Or.inl rfl))).sub (hb.atO hc ht false (!pos))).sub
    (ha.atO hc hu (i == 3) false)).sub (ha.atO hb hv (i == 3) false)
  simp only [slack,show decide (i ≥ 4) = false by simp; omega,
    show decide (i ≥ 5) = false by simp; omega,show decide (i ≥ 6) = false by simp; omega]
  apply e.cast
  · ring
  · cases pos <;> simp <;> ring

theorem atRepeated {V : ℝ → Ch} {b c s r : ℝ} {i : ℕ} {pos : Bool}
    (hi : i < 6) (hi' : i ≠ 3)
    (ha : Jet (fun t => (V t).a) 0 b)
    (hb : Jet (fun t => (V t).b) 0 b) (hc : Jet (fun t => (V t).c) 1 c)
    (ht : Jet (fun t => (V t).t₀) 0 s)
    (hu : Jet (fun t => (V t).t₁) 0 r) (hv : Jet (fun t => (V t).t₂) 1 c) :
    Jet (fun t => slack i pos (V t)) 0 0 := by
  have e := (((((ha.target (Or.inl rfl)).add (hb.target (Or.inl rfl))).add
    (hc.target (Or.inr rfl))).sub (hb.atL hc ht (i ≥ 4) (!pos))).sub
    (ha.atL hc hu (i ≥ 5) false)).sub (ha.atLlast hb hv)
  simp only [slack,show (i == 3) = false by simp [hi'],show decide (i ≥ 6) = false by simp; omega]
  apply e.cast <;> ring

end FejesToth.Charts
