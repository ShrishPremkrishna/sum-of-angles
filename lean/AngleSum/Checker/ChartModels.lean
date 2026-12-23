import AngleSum.Checker.ChartReal
import AngleSum.Checker.Elementary

/-! Compositional interpretation of the actual checker, including
all conditionals and the analytic branches used outside their sign region. -/
noncomputable section
namespace FejesToth.Charts
open Enclosure

structure ChartModel (c : Trial.Ch) (v : Pt → Ch) : Prop where
  a : Models c.a (fun p => (v p).a)
  b : Models c.b (fun p => (v p).b)
  c' : Models c.c (fun p => (v p).c)
  p : Models c.p (fun p => (v p).p)
  q : Models c.q (fun p => (v p).q)
  H : Models c.H (fun p => (v p).H)
  s : Models c.s (fun p => (v p).s)
  f : Models c.f (fun p => (v p).f)
  g : Models c.g (fun p => (v p).g)

theorem branch (e : Prop) [Decidable e] {s t : Trial.T} {v w : Fn}
    (hs : Models s v) (ht : Models t w) :
    Models (if e then s else t) (fun p => if e then v p else w p) := by
  by_cases h : e
  · simpa only [h,↓reduceIte] using hs
  · simpa only [h,↓reduceIte] using ht

theorem third_model : Models Trial.third (const (1/3)) := by
  simpa [Trial.third] using rat_model 1 (by decide : 0 < 3)

theorem zero_model : Models Trial.zero (const 0) := by
  apply scalar_model
  simp

set_option maxHeartbeats 1000000 in
theorem chart_model (i : ℕ) {X Y Z : Trial.T} {x y z : Fn}
    (hx : Models X x) (hy : Models Y y) (hz : Models Z z) :
    ChartModel (Trial.chart i X Y Z) (fun p => chart i (x p) (y p) (z p)) := by
  have hg := branch (i < 2) one_model hy
  have hf := branch (i == 6) hz hx
  have hr := branch (i == 6) hx one_model
  have hl := branch (i == 6) zero_model
    (branch (i == 5) ((one_model.sub hx).mul (one_model.sub hz)) (one_model.sub hx))
  have ho := branch (i < 2) (hx.mul (one_model.sub hy))
    (branch (i == 2) ((hx.mul hy.sq).mul (one_model.sub hz))
      (branch (i == 3) (hx.mul hy.sq) zero_model))
  have hm := branch (i < 2) ((hx.mul hy).mul (one_model.sub hz))
    (branch (i == 2) (hx.mul (one_model.sub hy.sq))
      (branch (i < 5) ((hx.mul (one_model.sub hy.sq)).mul (one_model.sub hz)) zero_model))
  have hd := branch (i < 2) ((hx.mul hy).mul hz)
    (branch (i == 2 || i == 6) ((hx.mul hy.sq).mul hz)
      (branch (i == 3) zero_model (hx.mul hy.sq)))
  have hw := branch (i == 3) ((hx.mul (one_model.sub hy.sq)).mul hz) zero_model
  have hu := branch (i < 4) zero_model (branch (i == 5)
    (hx.mul (one_model.sub hy.sq)) ((hx.mul (one_model.sub hy.sq)).mul hz))
  have hv := branch (i == 5) ((one_model.sub hx).mul hz)
    (branch (i == 6) (hx.mul (one_model.sub hz)) zero_model)
  have hj := branch (i == 6) (one_model.sub hx) zero_model
  have ha := ((third_model.mul (hw.add hu)).add (half_model.mul (hd.add hv))).add hj
  have hb := (ha.add (third_model.mul hu)).add (half_model.mul hm)
  have hc := (hb.add hl).add (half_model.mul hv)
  have hq := branch (i < 2) (half_model.sub ((quarter_model.mul hy).mul hz))
    (branch (i == 2) (half_model.sub ((quarter_model.mul hy.sq).mul hz))
      (branch (i == 3) (half_model.add ((((third_model.mul half_model).mul
        (one_model.sub hy.sq))).mul hz))
        (branch (i == 4) (((one_model.sub hy.sq).mul
          (half_model.sub ((third_model.mul half_model).mul hz))).add (quarter_model.mul hy.sq))
          ((third_model.mul (one_model.sub hy.sq)).add (quarter_model.mul hy.sq)))))
  have hH := branch (i < 2) ((half_model.mul (one_model.sub hy)).add
    ((quarter_model.mul hy).mul hz)) (branch (i == 2) (half_model.sub (quarter_model.mul hz))
      (branch (i == 3) half_model quarter_model))
  have hp := branch (i == 6) ((half_model.mul (one_model.sub hz)).add (hz.mul hq))
    (((hl.add (half_model.mul ((ho.add hm).add hv))).add (quarter_model.mul hd)).add
      (third_model.mul ((hw.add hw).add hu)))
  have hs := hp.add (hf.mul (hq.add (hg.sq.mul hH)))
  have hh := halfPi_model.mul hr
  exact ⟨ha,hb,hc,hp.mul (hh.mul hp).sinc,hq.mul (hh.mul (hf.mul hq)).sinc,
    hH.mul (hh.mul ((hf.mul hg.sq).mul hH)).sinc,hs.mul (hh.mul hs).sinc,hf,hg⟩

theorem pivot_model {B C T : Trial.T} {b c t : Fn} (hb : Models B b)
    (hc : Models C c) (ht : Models T t) (fp fo ft : Bool) :
    Models (Trial.pivot B C T fp fo ft) (fun p => pivot (b p) (c p) (t p) fp fo ft) := by
  have hs := ((one_model.sub hc).add hb).weight
  have hv := (one_model.sub hb).sub hc
  have hp := (branch fp hv.neg hv).weight
  have hr := (halfPi_model.mul ht).sin
  have hC := half_model.mul (hs.sub hp)
  have hq := hr.sq
  have hproj := branch ft ht.neg ht
  have hlam : Models Trial.lam (const lam) := by
    simpa [Trial.lam,lam] using rat_model 3 (by decide : 0 < 5)
  have hr₁ : Models (Trial.rat 3 10) (const (3/10)) := by
    simpa using rat_model 3 (by decide : 0 < 10)
  have hr₂ : Models (Trial.rat 3 4) (const (3/4)) := by
    simpa using rat_model 3 (by decide : 0 < 4)
  exact ((((one_model.sub hq).mul (hb.u.mul hc.u)).add
    (hq.mul ((half_model.add (half_model.mul (hs.add hp))).sub
      (hr₁.mul (hb.delta.add hc.delta))))).add
    (((hlam.mul hb.l).mul hc.l).mul (hproj.sub hq))).add
    ((branch fo hC.neg hC).mul ((hr₂.mul hr).add (quarter_model.mul ht)))

theorem ChartModel.slack {c : Trial.Ch} {v : Pt → Ch} (hc : ChartModel c v)
    (i : ℕ) (pos : Bool) :
    Models (Trial.slack i pos c) (fun p => Charts.slack i pos (v p)) := by
  have h₀ := (hc.g.slope (hc.s.mul hc.H) (hc.p.mul hc.q)).neg
  have h₁ := hc.g.slope (hc.p.mul hc.H) (hc.s.mul hc.q)
  have h₂ := (hc.f.mul hc.g).slope (hc.q.mul hc.H) (hc.s.mul hc.p)
  exact ((((hc.a.target.add hc.b.target).add hc.c'.target).sub
    (pivot_model hc.b hc.c' h₀ (i ≥ 4) false (!pos))).sub
    (pivot_model hc.a hc.c' h₁ (i ≥ 5) (i == 3) false)).sub
    (pivot_model hc.a hc.b h₂ (i ≥ 6) (i == 3) false)

theorem ChartModel.exclude {c : Trial.Ch} {v : Pt → Ch} (hc : ChartModel c v)
    (he : Trial.check (c.p*c.q-c.s*c.H*Trial.sq c.g) = true) {p : Pt} (hp : cube p) :
    0 < (v p).p*(v p).q-(v p).s*(v p).H*(v p).g^2 :=
  ((hc.p.mul hc.q).sub ((hc.s.mul hc.H).mul hc.g.sq)).check he hp

end FejesToth.Charts
