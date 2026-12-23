import AngleSum.AllMeasures.Scalar
import AngleSum.AllMeasures.Trial
import AngleSum.Checker.ChartCoords

/-! The real analytic extension on each chart. Its input is a quadruple
of real parameters, so both endpoint checks use the same proof. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real FejesToth.Charts Enclosure

def base (p : Endpt) (b c : ℝ) :=
  b*c + 1/2*p.g*(D b+D c)+1/2*(p.f-p.g)*(b*D c+c*D b) +
    (1/4*p.f^2-p.f*p.g-1/4*p.g^2-p.eta)*D b*D c

def analytic (p : Endpt) (b c t : ℝ) (flipP flipOdd flipT : Bool) :=
  let S := weight p.f (1-c+b)
  let v := 1-b-c
  let P := weight p.f (if flipP then -v else v)
  let r := sin (h*t)
  let C := 1/2*(S-P)
  let q := r^2
  let proj := if flipT then -t else t
  (1-q)*base p b c + q*(1/2+1/2*(S+P)-1/2*p.f*(D b+D c))
    + (1-p.g)*ell b*ell c*(proj-q) + (if flipOdd then -C else C)*((1-p.rho)*r+p.rho*t)

def gap (p : Endpt) (i : ℕ) (pos : Bool) (v : Ch) : ℝ :=
  v.a + v.b + v.c -
    analytic p v.b v.c v.t₀ (i >= 4) false (!pos) -
    analytic p v.a v.c v.t₁ (i >= 5) (i == 3) false -
    analytic p v.a v.b v.t₂ (i >= 6) (i == 3) false

def RealCheck (p : Endpt) : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  ∀ x y z : ℝ, domain i x y z →
    let v := chart i x y z
    (i = 6 ∧ pos = true ∧ 0 < v.p*v.q-v.s*v.H*v.g^2) ∨ 0 ≤ gap p i pos v

def boxGap (p : Endpt) (i : ℕ) (pos : Bool) (b : Trial.Box) : Fn :=
  fun x => gap p i pos (realChart i b x)

def Zeros (p : Endpt) : Prop := ∀ {i d : ℕ} {pos : Bool} {b : Trial.Box},
  i < 7 → (i = 3 → pos = false) → Grid d b →
    (boxFaces i pos b).Zeros (boxGap p i pos b)

def Roots (e : Bool) : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  Trial.AllMeasures.Cover e i pos 0 0

private theorem constants (e : Bool) :
    Models (Trial.AllMeasures.f e) (const (endpoint e).f) ∧
    Models (Trial.AllMeasures.g e) (const (endpoint e).g) ∧
    Models (Trial.AllMeasures.rho e) (const (endpoint e).rho) ∧
    Models (Trial.AllMeasures.eta e) (const (endpoint e).eta) := by
  cases e
  · refine ⟨quarter_model,half_model,?_,?_⟩
    · simpa [Trial.AllMeasures.rho,endpoint,low] using rat_model 59 (by decide : 0 < 100)
    · simpa [Trial.AllMeasures.eta,endpoint,low] using rat_model 7 (by decide : 0 < 50)
  · refine ⟨?_,?_,?_,?_⟩
    · simpa [Trial.AllMeasures.f,endpoint,high] using rat_model 9 (by decide : 0 < 10)
    · simpa [Trial.AllMeasures.g,endpoint,high] using rat_model 9 (by decide : 0 < 110)
    · simpa [Trial.AllMeasures.rho,endpoint,high] using rat_model 329 (by decide : 0 < 1000)
    · simpa [Trial.AllMeasures.eta,endpoint,high] using rat_model 14 (by decide : 0 < 25)

private theorem analytic_model (e : Bool) {B C T : Trial.T} {b c t : Fn} (hb : Models B b)
    (hc : Models C c) (ht : Models T t) (fp fo ft : Bool) :
    Models (Trial.AllMeasures.pivot e B C T fp fo ft)
      (fun x => analytic (endpoint e) (b x) (c x) (t x) fp fo ft) := by
  obtain ⟨hf,hg,hrho,heta⟩ := constants e
  have h11 : Models (Trial.rat 11 20) (const (11/20)) := by
    simpa using rat_model 11 (by decide : 0 < 20)
  have hw {U : Trial.T} {u : Fn} (hu : Models U u) :=
    (hu.sub half_model).add (hf.mul hu.delta)
  have hl {U : Trial.T} {u : Fn} (hu : Models U u) :=
    (one_model.sub hu).sub (h11.mul hu.delta)
  have hs := hw ((one_model.sub hc).add hb)
  have hv := (one_model.sub hb).sub hc
  have hp := hw (branch fp hv.neg hv)
  have hr := (halfPi_model.mul ht).sin
  have hC := half_model.mul (hs.sub hp)
  have hq := hr.sq
  have hproj := branch ft ht.neg ht
  have ha := (((quarter_model.mul hf.sq).sub (hf.mul hg)).sub (quarter_model.mul hg.sq)).sub heta
  have he := (((hb.mul hc).add ((half_model.mul hg).mul (hb.delta.add hc.delta))).add
    ((half_model.mul (hf.sub hg)).mul ((hb.mul hc.delta).add (hc.mul hb.delta)))).add
    ((ha.mul hb.delta).mul hc.delta)
  exact ((((one_model.sub hq).mul he).add
    (hq.mul ((half_model.add (half_model.mul (hs.add hp))).sub
      ((half_model.mul hf).mul (hb.delta.add hc.delta))))).add
    ((((one_model.sub hg).mul (hl hb)).mul (hl hc)).mul (hproj.sub hq))).add
    ((branch fo hC.neg hC).mul (((one_model.sub hrho).mul hr).add (hrho.mul ht)))

theorem gap_model (e : Bool) {c : Trial.Ch} {v : Pt → Ch} (hc : ChartModel c v)
    (i : ℕ) (pos : Bool) :
    Models (Trial.AllMeasures.slack e i pos c) (fun x => gap (endpoint e) i pos (v x)) := by
  have h₀ := (hc.g.slope (hc.s.mul hc.H) (hc.p.mul hc.q)).neg
  have h₁ := hc.g.slope (hc.p.mul hc.H) (hc.s.mul hc.q)
  have h₂ := (hc.f.mul hc.g).slope (hc.q.mul hc.H) (hc.s.mul hc.p)
  exact ((((hc.a.add hc.b).add hc.c').sub
    (analytic_model e hc.b hc.c' h₀ (i ≥ 4) false (!pos))).sub
    (analytic_model e hc.a hc.c' h₁ (i ≥ 5) (i == 3) false)).sub
    (analytic_model e hc.a hc.b h₂ (i ≥ 6) (i == 3) false)

open Trial
theorem find_leaf {e : Bool} {i : ℕ} {pos : Bool} {d p : ℕ} (t : Trial.AllMeasures.Cover e i pos d p)
    (hp : p < 2^d) {x y z : ℝ} (h : InBox (decode i p d) x y z) :
    ∃ n m, Trial.AllMeasures.accept e i pos n m = true ∧ InBox (decode i m n) x y z := by
  induction t with
  | leaf e => exact ⟨_,_,e,h⟩
  | @split d p _ _ left right =>
    rcases in_cut (j := d) h with e|e
    · exact left (by rw [Nat.two_pow_succ]; omega) (by rwa [(children i hp).1])
    · exact right (by rw [Nat.two_pow_succ,Nat.shiftLeft_eq,one_mul]; omega)
        (by rwa [(children i hp).2])

theorem real_check {e : Bool} (signRule : PassesRule) (zeros : Zeros (endpoint e)) : Roots e → RealCheck (endpoint e) := by
  intro roots i hi pos hp x y z h
  obtain ⟨n,m,ok,ex,ey,ez⟩ := find_leaf (roots i hi pos hp) (by decide) (in_start hi h)
  obtain ⟨a,⟨ha,ha'⟩,ea⟩ := value_surj ex
  obtain ⟨b,⟨hb,hb'⟩,eb⟩ := value_surj ey
  obtain ⟨c,⟨hc,hc'⟩,ec⟩ := value_surj ez
  let B := decode i m n
  have hin : Inward (face B.x) (face B.y) (face B.z) (a,b,c) :=
    ⟨⟨ha,hb,hc⟩,ha',hb',hc'⟩
  have he : realChart i B (a,b,c) = Charts.chart i x y z := by
    simp only [realChart,B,ea,eb,ec]
  dsimp only
  rw [← he]
  obtain ⟨hd,ok'⟩ := Bool.and_eq_true_iff.mp ok
  have hn : n ≤ 45 := of_decide_eq_true hd
  have g : Grid n B := grid hi hn
  have hm := box_model (i := i) hn g
  rcases Bool.or_eq_true_iff.mp ok' with he'|he'
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he'
    obtain ⟨hi',hp'⟩ := Bool.and_eq_true_iff.mp h₁
    exact Or.inl ⟨eq_of_beq hi',hp',hm.exclude h₂ hin.1⟩
  · exact Or.inr (signRule (gap_model e hm i pos) he' hin (zeros hi hp g))

end FejesToth.AllMeasures.Verify
