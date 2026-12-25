import AngleSum.Sharp.Branch
import AngleSum.Checker.Faces

/-! The integer test encloses `gap`, and the boxes of a `Cover` cover its root. -/
noncomputable section
namespace FejesToth.Sharp
open Real FejesToth.Charts Enclosure

structure SideModel (S : Trial.Sharp.Side) (v : Fn) : Prop where
  v' : Models S.v v
  d : Models S.d (fun p => D (v p))
  k : Models S.k (fun p => cos (π*v p))
  s : Models S.s (fun p => s (v p))
  q : Models S.q (fun p => q (v p))
  g : Models S.g (fun p => cubic (v p))

theorem Models.of {t : Trial.T} {u v : Fn} (hu : Models t u) (e : ∀ p, u p = v p) : Models t v := by
  rwa [show v = u from (funext e).symm]

theorem side_model {S : Trial.T} {v : Fn} (hv : Models S v) : SideModel (Trial.Sharp.side S) v := by
  have hy := (halfPi_model.mul hv).sin.sq
  have hk : Models (Trial.Sharp.side S).k (fun p => cos (π*v p)) := by
    refine Models.of (one_model.sub (hy.add hy)) fun p => ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, const]
    rw [show π*v p = 2*(h*v p) by unfold h; ring, cos_two_mul]
    change 1-(sin (h*v p)^2+sin (h*v p)^2) = _
    linear_combination -2*sin_sq_add_cos_sq (h*v p)
  have hs : Models (Trial.Sharp.side S).s (fun p => s (v p)) := by
    have hw := branch (Trial.center S > ((Trial.F/2 : Nat) : Int)) (one_model.sub hv) hv
    refine Models.of (halfPi_model.mul (hw.add hw)).sin fun p => ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, const, s]
    split_ifs
    · rw [← sin_pi_sub (π*v p)]
      congr 1
      change h*((1-v p)+(1-v p)) = _
      unfold h
      ring
    · congr 1
      change h*(v p+v p) = _
      unfold h
      ring
  refine ⟨hv, hv.sub hy, hk, hs, hv.mul (one_model.sub hv), ?_⟩
  refine Models.of (hk.mul hs.sq).times4.neg fun p => ?_
  simp only [Pi.neg_apply, Pi.mul_apply, cubic, s]
  ring

private theorem rm (a : ℤ) (b : ℕ) (hb : 0 < b) {r : ℝ} (e : (a:ℝ)/b = r) :
    Models (Trial.rat a b) (const r) := e ▸ rat_model a hb

theorem pivot_model {B C : Trial.Sharp.Side} {T : Trial.T} {b c t : Fn} (hb : SideModel B b)
    (hc : SideModel C c) (ht : Models T t) (fp fo ft : Bool) :
    Models (Trial.Sharp.pivot B C T fp fo ft) (fun p => full (b p) (c p) (t p) fp fo ft) := by
  have f := rm 43 50 (by decide) (r := 43/50) (by norm_num)
  have g := rm 43 900 (by decide) (r := 43/900) (by norm_num)
  have a := rm (-2187967) 5062500 (by decide) (r := -2187967/5062500) (by norm_num)
  have k1 := rm 486164 1000000 (by decide) (r := 486164/1000000) (by norm_num)
  have k2 := rm 249114 1000000 (by decide) (r := 249114/1000000) (by norm_num)
  have aR := rm 120048 1000000 (by decide) (r := 120048/1000000) (by norm_num)
  have x1 := rm 3581 1000000 (by decide) (r := 3581/1000000) (by norm_num)
  have x2 := rm 338 1000000 (by decide) (r := 338/1000000) (by norm_num)
  have r0 := rm 685039934 1000000 (by decide) (r := 685039934/1000000) (by norm_num)
  have r1 := rm (-179835017) 1000000 (by decide) (r := -179835017/1000000) (by norm_num)
  have r2 := rm 47211151 1000000 (by decide) (r := 47211151/1000000) (by norm_num)
  have hu := (one_model.sub hb.v').sub hc.v'
  have hS := (half_model.sub hc.v').add hb.v'
  have hP := (branch fp hu.neg hu).sub half_model
  have hr := (halfPi_model.mul ht).sin
  have hq := hr.sq
  have hproj := branch ft ht.neg ht
  have hF := half_model.mul (one_model.add f)
  have hf := half_model.mul f
  have hD := hb.d.mul hc.d
  have hss := hb.s.mul hc.s
  have hC := (hF.mul (hS.sub hP)).sub (hf.mul hss)
  have hR := (((aR.mul (half_model.mul (hS.sub hP))).add (r0.mul (hb.q.mul hc.q))).add
    (r1.mul ((hb.q.mul hc.s).add (hb.s.mul hc.q)))).add (r2.mul hss)
  have hE := ((((((hb.v'.mul hc.v').add ((half_model.mul g).mul (hb.d.add hc.d))).add
    ((half_model.mul (f.sub g)).mul ((hb.v'.mul hc.d).add (hc.v'.mul hb.d)))).add (a.mul hD)).sub
    (x1.mul ((hb.d.mul hc.g).add (hb.g.mul hc.d)))).sub (x2.mul (hb.g.mul hc.g)))
  have hW := (((one_model.sub g).mul ((one_model.sub hb.v').mul (one_model.sub hc.v'))).sub
    (k1.mul (((one_model.sub hb.v').mul hc.d).add (hb.d.mul (one_model.sub hc.v'))))).add (k2.mul hD)
  have hodd := (hC.mul hr).add (hR.mul (ht.sub hr))
  have hh := ((((one_model.sub hq).mul hE).add
    (hq.mul (((half_model.add (hF.mul (hS.add hP))).sub (hf.mul (hb.k.mul hc.k))).sub
      (hf.mul (hb.d.add hc.d))))).add (hW.mul (hproj.sub hq))).add (branch fo hodd.neg hodd)
  exact Models.of hh fun p => quick_eq (b p) (c p) (t p) fp fo ft

theorem gap_model {c : Trial.Ch} {v : Pt → Ch} (hc : ChartModel c v) (i : ℕ) (pos : Bool) :
    Models (Trial.Sharp.slack i pos c) (fun x => gap i pos (v x)) := by
  have h₀ := (hc.g.slope (hc.s.mul hc.H) (hc.p.mul hc.q)).neg
  have h₁ := hc.g.slope (hc.p.mul hc.H) (hc.s.mul hc.q)
  have h₂ := (hc.f.mul hc.g).slope (hc.q.mul hc.H) (hc.s.mul hc.p)
  have ha := side_model hc.a
  have hb := side_model hc.b
  have hc' := side_model hc.c'
  exact ((((hc.a.add hc.b).add hc.c').sub
    (pivot_model hb hc' h₀ (i ≥ 4) false (!pos))).sub
    (pivot_model ha hc' h₁ (i ≥ 5) (i == 3) false)).sub
    (pivot_model ha hb h₂ (i ≥ 6) (i == 3) false)

open Trial

def Roots : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  Trial.Sharp.Cover i pos 0 (start i)

def RealCheck : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  ∀ x y z : ℝ, domain i x y z →
    let v := Charts.chart i x y z
    (i = 6 ∧ pos = true ∧ 0 < v.p*v.q-v.s*v.H*v.g^2) ∨ 0 ≤ gap i pos v

def boxGap (i : ℕ) (pos : Bool) (b : Box) : Fn := fun x => gap i pos (realChart i b x)

def Zeros : Prop := ∀ {i d : ℕ} {pos : Bool} {b : Box},
  i < 7 → (i = 3 → pos = false) → Grid d b → (boxFaces i pos b).Zeros (boxGap i pos b)

theorem _root_.FejesToth.Charts.Grid.cut {d : ℕ} {b : Box} (hg : Grid d b) (hd : d ≤ 45) (j : ℕ) (e : Bool) :
    Grid (d+1) (Trial.cut b j e) := by
  obtain ⟨hx,hy,hz⟩ := hg
  unfold Trial.cut
  split_ifs
  · exact ⟨hx.bisect (by omega) _,hy.next,hz.next⟩
  · exact ⟨hx.next,hy.bisect (by omega) _,hz.next⟩
  · exact ⟨hx.next,hy.next,hz.bisect (by omega) _⟩

theorem depth_le {i : ℕ} {pos : Bool} {d : ℕ} {b : Box} (t : Trial.Sharp.Cover i pos d b) :
    d ≤ 45 := by
  induction t with
  | leaf e => exact of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
  | split _ _ _ left _ => omega

theorem find_leaf {i : ℕ} {pos : Bool} {d : ℕ} {b : Box} (t : Trial.Sharp.Cover i pos d b)
    (hg : Grid d b) {x y z : ℝ} (h : InBox b x y z) :
    ∃ n c, Trial.Sharp.accept i pos n c = true ∧ Grid n c ∧ InBox c x y z := by
  induction t with
  | leaf e => exact ⟨_, _, e, hg, h⟩
  | @split d b j l _ left right =>
    have hd : d ≤ 45 := (Nat.le_succ d).trans (depth_le l)
    rcases in_cut (j := j) h with e|e
    · exact left (hg.cut hd j false) e
    · exact right (hg.cut hd j true) e

theorem real_check (zeros : Zeros) : Roots → RealCheck := by
  intro roots i hi pos hp x y z h
  have g₀ : Grid 0 (start i) := grid (p := 0) hi (Nat.zero_le _)
  obtain ⟨n,B,ok,g,ex,ey,ez⟩ := find_leaf (roots i hi pos hp) g₀ (in_start hi h)
  obtain ⟨a,⟨ha,ha'⟩,ea⟩ := value_surj ex
  obtain ⟨b,⟨hb,hb'⟩,eb⟩ := value_surj ey
  obtain ⟨c,⟨hc,hc'⟩,ec⟩ := value_surj ez
  have hin : Inward (face B.x) (face B.y) (face B.z) (a,b,c) :=
    ⟨⟨ha,hb,hc⟩,ha',hb',hc'⟩
  have he : realChart i B (a,b,c) = Charts.chart i x y z := by
    simp only [realChart,ea,eb,ec]
  dsimp only
  rw [← he]
  obtain ⟨hd,ok'⟩ := Bool.and_eq_true_iff.mp ok
  have hm := box_model (i := i) (of_decide_eq_true hd) g
  rcases Bool.or_eq_true_iff.mp ok' with he'|he'
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he'
    obtain ⟨hi',hp'⟩ := Bool.and_eq_true_iff.mp h₁
    exact Or.inl ⟨eq_of_beq hi',hp',hm.exclude h₂ hin.1⟩
  · exact Or.inr (passes_rule (gap_model hm i pos) he' hin (zeros hi hp g))

end FejesToth.Sharp
