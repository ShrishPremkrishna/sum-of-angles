import AngleSum.AllMeasures.Faces
import AngleSum.Checker.ChartDifferential

/-! First differentials at O and L. We use the existing one-variable
jet rules, including the derivative of D and the sign flags. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real FejesToth.Charts
variable {v w : ℝ → ℝ} {a b c d : ℝ}

def dw (p : Endpt) (a b : ℝ) := b-0+(0*D a+p.f*Jet.dD a b)
def dl (a b : ℝ) := 0-b-(0*D a+11/20*Jet.dD a b)

theorem weight_jet (p : Endpt) (hv : Jet v a b) :
    Jet (fun t => weight p.f (v t)) (weight p.f a) (dw p a b) :=
  (hv.sub (Jet.const (1/2))).add ((Jet.const p.f).mul hv.delta)

theorem ell_jet (hv : Jet v a b) : Jet (fun t => ell (v t)) (ell a) (dl a b) :=
  ((Jet.const 1).sub hv).sub ((Jet.const (11/20)).mul hv.delta)

def db (p : Endpt) (a c b d : ℝ) :=
  b*c+a*d + (0*(D a+D c)+1/2*p.g*(Jet.dD a b+Jet.dD c d)) +
  (0*(a*D c+c*D a)+1/2*(p.f-p.g)*(b*D c+a*Jet.dD c d+(d*D a+c*Jet.dD a b))) +
  ((0*D a+(1/4*p.f^2-p.f*p.g-1/4*p.g^2-p.eta)*Jet.dD a b)*D c+
    (1/4*p.f^2-p.f*p.g-1/4*p.g^2-p.eta)*D a*Jet.dD c d)

theorem base_jet (p : Endpt) (hv : Jet v a b) (hw : Jet w c d) :
    Jet (fun t => base p (v t) (w t)) (base p a c) (db p a c b d) :=
  (((hv.mul hw).add ((Jet.const (1/2*p.g)).mul (hv.delta.add hw.delta))).add
    ((Jet.const (1/2*(p.f-p.g))).mul ((hv.mul hw.delta).add (hw.mul hv.delta)))).add
    (((Jet.const (1/4*p.f^2-p.f*p.g-1/4*p.g^2-p.eta)).mul hv.delta).mul hw.delta)

def diff (p : Endpt) (b c t x y z : ℝ) (fp fo ft : Bool) : ℝ :=
  let S := weight p.f (1-c+b)
  let S' := dw p (1-c+b) (0-y+x)
  let P := weight p.f (if fp then -(1-b-c) else 1-b-c)
  let P' := dw p (if fp then -(1-b-c) else 1-b-c) (if fp then -(0-x-y) else 0-x-y)
  let r := Real.sin (h*t)
  let r' := cos (h*t)*(0*t+h*z)
  let q := r^2
  let q' := 2*r*r'
  let C := 1/2*(S-P)
  let C' := 0*(S-P)+1/2*(S'-P')
  (0-q')*base p b c+(1-q)*db p b c x y +
    (q'*(1/2+1/2*(S+P)-1/2*p.f*(D b+D c))+
      q*(0+(0*(S+P)+1/2*(S'+P'))-(0*(D b+D c)+1/2*p.f*(Jet.dD b x+Jet.dD c y)))) +
    (((0*ell b+(1-p.g)*dl b x)*ell c+(1-p.g)*ell b*dl c y)*((if ft then -t else t)-q) +
      (1-p.g)*ell b*ell c*((if ft then -z else z)-q')) +
    ((if fo then -C' else C')*((1-p.rho)*r+p.rho*t)+(if fo then -C else C)*
      (0*r+(1-p.rho)*r'+(0*t+p.rho*z)))

theorem analytic_jet (p : Endpt) {T : ℝ → ℝ} {r s : ℝ} (hv : Jet v a b) (hw : Jet w c d)
    (ht : Jet T r s) (fp fo ft : Bool) :
    Jet (fun t => analytic p (v t) (w t) (T t) fp fo ft) (analytic p a c r fp fo ft)
      (diff p a c r b d s fp fo ft) := by
  have hS := weight_jet p (((Jet.const 1).sub hw).add hv)
  have hP := weight_jet p ((((Jet.const 1).sub hv).sub hw).sign fp)
  have hr := ((Jet.const h).mul ht).sin
  have hC := (Jet.const (1/2)).mul (hS.sub hP)
  have hq := hr.sq
  exact (((((Jet.const 1).sub hq).mul (base_jet p hv hw)).add
    (hq.mul (((Jet.const (1/2)).add ((Jet.const (1/2)).mul (hS.add hP))).sub
      ((Jet.const (1/2*p.f)).mul (hv.delta.add hw.delta))))).add
    ((((Jet.const (1-p.g)).mul (ell_jet hv)).mul (ell_jet hw)).mul ((ht.sign ft).sub hq))).add
    ((hC.sign fo).mul (((Jet.const (1-p.rho)).mul hr).add ((Jet.const p.rho).mul ht)))

theorem atO (p : Endpt) {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 0 d)
    (ht : Jet T 0 s) (fo ft : Bool) :
    Jet (fun t => analytic p (v t) (w t) (T t) false fo ft) 0
      (p.g/2*(b+d)+(1-p.g)*(if ft then -s else s)) := by
  apply (analytic_jet p hv hw ht false fo ft).cast
  · simp [branch_transverse,D_zero]
  · norm_num [diff,db,dl,Jet.dD,dw,ell,D_zero,ite_self]
    left
    ring

theorem atL (p : Endpt) {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 1 d)
    (ht : Jet T 0 s) (fp ft : Bool) :
    Jet (fun t => analytic p (v t) (w t) (T t) fp false ft) 0 ((1+p.f/2)*b+p.g/2*d) := by
  apply (analytic_jet p hv hw ht fp false ft).cast
  · simp [branch_transverse,D_one]
  · norm_num [diff,db,dl,Jet.dD,dw,ell,D_zero,D_one,h]
    ring

theorem atLlast (p : Endpt) {T : ℝ → ℝ} {s : ℝ} (hv : Jet v 0 b) (hw : Jet w 0 b)
    (ht : Jet T 1 s) :
    Jet (fun t => analytic p (v t) (w t) (T t) false false false) 1
      (-p.f*b+(1-p.g)*s) := by
  apply (analytic_jet p hv hw ht false false false).cast
  · rw [branch_plus]; norm_num [weight,D_one,D_zero]
  · norm_num [diff,db,dl,Jet.dD,dw,ell,D_zero,D_one,h]
    ring

theorem orthogonal_jet (p : Endpt) {V : ℝ → Ch} {a b c : ℝ} {i : ℕ} {pos : Bool}
    (hi : i < 4) (ha : Jet (fun t => (V t).a) 0 a)
    (hb : Jet (fun t => (V t).b) 0 b) (hc : Jet (fun t => (V t).c) 0 c)
    (ht : Jet (fun t => (V t).t₀) 0 (if pos then a else -a))
    (hu : Jet (fun t => (V t).t₁) 0 b) (hv : Jet (fun t => (V t).t₂) 0 c) :
    Jet (fun t => gap p i pos (V t)) 0 0 := by
  have e := ((((ha.add hb).add
    hc).sub (atO p hb hc ht false (!pos))).sub
    (atO p ha hc hu (i == 3) false)).sub (atO p ha hb hv (i == 3) false)
  simp only [gap,show decide (i ≥ 4) = false by simp; omega,
    show decide (i ≥ 5) = false by simp; omega,show decide (i ≥ 6) = false by simp; omega]
  apply e.cast
  · ring
  · cases pos <;> simp <;> ring

theorem repeated_jet (p : Endpt) {V : ℝ → Ch} {b c s r : ℝ} {i : ℕ} {pos : Bool}
    (hi : i < 6) (hi' : i ≠ 3)
    (ha : Jet (fun t => (V t).a) 0 b)
    (hb : Jet (fun t => (V t).b) 0 b) (hc : Jet (fun t => (V t).c) 1 c)
    (ht : Jet (fun t => (V t).t₀) 0 s)
    (hu : Jet (fun t => (V t).t₁) 0 r) (hv : Jet (fun t => (V t).t₂) 1 c) :
    Jet (fun t => gap p i pos (V t)) 0 0 := by
  have e := ((((ha.add hb).add
    hc).sub (atL p hb hc ht (i ≥ 4) (!pos))).sub
    (atL p ha hc hu (i ≥ 5) false)).sub (atLlast p ha hb hv)
  simp only [gap,show (i == 3) = false by simp [hi'],show decide (i ≥ 6) = false by simp; omega]
  apply e.cast <;> ring

end FejesToth.AllMeasures.Verify
