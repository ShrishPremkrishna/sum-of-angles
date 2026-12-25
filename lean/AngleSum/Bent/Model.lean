import AngleSum.Bent.Branch
import AngleSum.Sharp.Model
import AngleSum.Checker.Faces

/-! The integer test encloses `gap`, and the boxes of a `Cover` cover its root. -/
noncomputable section
namespace FejesToth.Bent
open Real FejesToth.Charts Enclosure
open Sharp (q s cubic Models.of)

structure SideModel (S : Trial.Bent.Side) (v : Fn) : Prop where
  v' : Models S.v v
  k : Models S.k (fun p => cos (π*v p))
  d : Models S.d (fun p => D (v p))
  g : Models S.g (fun p => cubic (v p))
  u : Models S.u (fun p => U (v p))
  q : Models S.q (fun p => q (v p))
  s : Models S.s (fun p => s (v p))
  w : Models S.w (fun p => V (v p))
  l1 : Models S.l1 (fun p => 1-v p + 844375/1000000*D (v p) + 68331/1000000*cubic (v p) - U (v p))
  l2 : Models S.l2 (fun p => 1-v p - 635535/1000000*D (v p) + 16954/1000000*cubic (v p) - U (v p))
  l3 : Models S.l3 (fun p => 1-v p - D (v p) + 58485/1000000*cubic (v p) + 1532461/1000000*U (v p))
  m : Models S.m (fun p => 21/1460+1491/2920*v p)

theorem rm (a : ℤ) (b : ℕ) (hb : 0 < b) {r : ℝ} (e : (a:ℝ)/b = r) :
    Models (Trial.rat a b) (const r) := e ▸ rat_model a hb

theorem mm (a : ℤ) {r : ℝ} (e : (a:ℝ)/1000000 = r) : Models (Trial.Bent.mil a) (const r) :=
  rm a 1000000 (by decide) (by exact_mod_cast e)

theorem side_model {S : Trial.T} {v : Fn} (hv : Models S v) : SideModel (Trial.Bent.side S) v := by
  have o := Sharp.side_model hv
  have he := one_model.sub hv
  have hw : Models (Trial.Bent.side S).w (fun p => V (v p)) := by
    have dl := rm 3 100 (by decide) (r := 3/100) (by norm_num)
    have sc := rm 32 1 (by decide) (r := 32) (by norm_num)
    have eta := rm 618 625 (by decide) (r := 618/625) (by norm_num)
    exact dl.mul (one_model.sub (eta.mul (((sc.mul o.q).add eta).invSqrt.sq)))
  have hu : Models (Trial.Bent.side S).u (fun p => U (v p)) := by
    refine Models.of ((he.sub hv).mul hw) fun p => ?_
    simp only [Pi.sub_apply, Pi.mul_apply, const, U]
    ring
  refine ⟨hv, o.k, o.d, o.g, hu, o.q, o.s, hw, ?_, ?_, ?_, ?_⟩
  · exact ((he.add ((mm 844375 (by norm_num)).mul o.d)).add ((mm 68331 (by norm_num)).mul o.g)).sub hu
  · exact ((he.sub ((mm 635535 (by norm_num)).mul o.d)).add ((mm 16954 (by norm_num)).mul o.g)).sub hu
  · exact ((he.sub o.d).add ((mm 58485 (by norm_num)).mul o.g)).add ((mm 1532461 (by norm_num)).mul hu)
  · exact (rm 21 1460 (by decide) (by norm_num)).add ((rm 1491 2920 (by decide) (by norm_num)).mul hv)

theorem pivot_model {B C : Trial.Bent.Side} {T : Trial.T} {b c t : Fn} (hb : SideModel B b)
    (hc : SideModel C c) (ht : Models T t) (fp fo ft : Bool) :
    Models (Trial.Bent.pivot B (Trial.Bent.left B) C T fp fo ft)
      (fun p => full (b p) (c p) (t p) fp fo ft) := by
  have hf := rm 21 40 (by decide) (r := 21/40) (by norm_num)
  have hF := rm 41 40 (by decide) (r := 41/40) (by norm_num)
  have a := rm 204299503 333062500 (by decide) (r := 204299503/333062500) (by norm_num)
  have aR := mm 478563 (r := 478563/1000000) (by norm_num)
  have x12 := mm (-74835) (r := -74835/1000000) (by norm_num)
  have x13 := mm 1312878 (r := 1312878/1000000) (by norm_num)
  have x22 := mm (-7106) (r := -7106/1000000) (by norm_num)
  have x23 := mm 216453 (r := 216453/1000000) (by norm_num)
  have x33 := mm (-1136105) (r := -1136105/1000000) (by norm_num)
  have r11 := mm 1340941017 (r := 1340941017/1000000) (by norm_num)
  have r12 := mm (-327192895) (r := -327192895/1000000) (by norm_num)
  have r13 := mm (-454317627) (r := -454317627/1000000) (by norm_num)
  have r22 := mm 80191561 (r := 80191561/1000000) (by norm_num)
  have r23 := mm 104162222 (r := 104162222/1000000) (by norm_num)
  have r33 := mm 209577317 (r := 209577317/1000000) (by norm_num)
  have o1 := mm 58812 (r := 58812/1000000) (by norm_num)
  have o2 := mm 394186 (r := 394186/1000000) (by norm_num)
  have o3 := rm 18915573 36500000 (by decide) (r := 18915573/36500000) (by norm_num)
  have hu := (one_model.sub hb.v').sub hc.v'
  have hS := (half_model.sub hc.v').add hb.v'
  have hP := (branch fp hu.neg hu).sub half_model
  have hr := (halfPi_model.mul ht).sin
  have hq := hr.sq
  have hproj := branch ft ht.neg ht
  have hC := (hF.mul (hS.sub hP)).sub (hf.mul (hb.s.mul hc.s))
  have hR := (aR.mul (half_model.mul (hS.sub hP))).add
    ((((((r11.mul hb.q).add (r12.mul hb.s)).add (r13.mul hb.w)).mul hc.q).add
      ((((r12.mul hb.q).add (r22.mul hb.s)).add (r23.mul hb.w)).mul hc.s)).add
      ((((r13.mul hb.q).add (r23.mul hb.s)).add (r33.mul hb.w)).mul hc.w))
  have hE := ((hb.v'.mul hc.v').add (hb.d.mul hc.m)).add
    (((((((a.mul hb.d).sub (x12.mul hb.g)).sub (x13.mul hb.u)).add hb.m).mul hc.d).add
      ((((x12.mul hb.d).add (x22.mul hb.g)).add (x23.mul hb.u)).neg.mul hc.g)).add
      ((((x13.mul hb.d).add (x23.mul hb.g)).add (x33.mul hb.u)).neg.mul hc.u))
  have hW := (((o1.mul hb.l1).mul hc.l1).add ((o2.mul hb.l2).mul hc.l2)).add ((o3.mul hb.l3).mul hc.l3)
  have hodd := (hC.mul hr).add (hR.mul (ht.sub hr))
  have hh := ((((one_model.sub hq).mul hE).add
    (hq.mul ((half_model.add (hF.mul (hS.add hP))).sub
      (hf.mul ((hb.k.mul hc.k).add (hb.d.add hc.d)))))).add
    (hW.mul (hproj.sub hq))).add (branch fo hodd.neg hodd)
  exact Models.of hh fun p => quick_eq (b p) (c p) (t p) fp fo ft

theorem gap_model {c : Trial.Ch} {v : Pt → Ch} (hc : ChartModel c v) (i : ℕ) (pos : Bool) :
    Models (Trial.Bent.slack i pos c) (fun x => gap i pos (v x)) := by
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
  Trial.Bent.Cover i pos 0 (start i)

def RealCheck : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  ∀ x y z : ℝ, domain i x y z →
    let v := Charts.chart i x y z
    (i = 6 ∧ pos = true ∧ 0 < v.p*v.q-v.s*v.H*v.g^2) ∨ 0 ≤ gap i pos v

def boxGap (i : ℕ) (pos : Bool) (b : Box) : Fn := fun x => gap i pos (realChart i b x)

def Zeros : Prop := ∀ {i d : ℕ} {pos : Bool} {b : Box},
  i < 7 → (i = 3 → pos = false) → Grid d b → (boxFaces i pos b).Zeros (boxGap i pos b)

theorem depth_le {i : ℕ} {pos : Bool} {d : ℕ} {b : Box} (t : Trial.Bent.Cover i pos d b) :
    d ≤ 45 := by
  induction t with
  | leaf e => exact of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
  | split _ _ _ left _ => omega

theorem find_leaf {i : ℕ} {pos : Bool} {d : ℕ} {b : Box} (t : Trial.Bent.Cover i pos d b)
    (hg : Grid d b) {x y z : ℝ} (h : InBox b x y z) :
    ∃ n c, Trial.Bent.accept i pos n c = true ∧ Grid n c ∧ InBox c x y z := by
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

end FejesToth.Bent
