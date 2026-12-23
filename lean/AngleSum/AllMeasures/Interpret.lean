import AngleSum.AllMeasures.Branch
import AngleSum.AllMeasures.Geometry

/-! Symmetries, parallel triples and the interpretation of each real
chart. The ordered spherical triangles and half angles are shared. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real FejesToth.Charts

def atEdge (p : Endpt) (x y z : ℝ) := kernel p (K y) (K z) (projection x y z)
def OrderedBound (p : Endpt) (x y z : ℝ) :=
  atEdge p x y z + atEdge p y z x + atEdge p z x y ≤ K x + K y + K z

variable {p : Endpt}

theorem swap (b c r : ℝ) : kernel p b c r = kernel p c b r := by
  have e : S p.f b c = S p.f c b := by rw [S,S,abs_sub_comm]
  have e' : P p.f b c = P p.f c b := by rw [P,P,sub_right_comm]
  unfold kernel even C
  rw [e,e']
  ring

theorem edge_symm (x y z : ℝ) : atEdge p x y z = atEdge p x z y := by
  unfold atEdge projection
  rw [swap, mul_comm y z, mul_comm (√(1-y^2))]

theorem edge_even {x y z : ℝ} (e : y*z = 0) : atEdge p (-x) y z = atEdge p x y z := by
  have ec : C p.f (K y) (K z) = 0 := by
    rcases mul_eq_zero.mp e with rfl|rfl
    · simp [K_zero,C,S,P,abs_of_nonneg K_nonneg,abs_of_nonneg (sub_nonneg.mpr K_le)]
    · simp [K_zero,C,S,P,abs_of_nonneg K_nonneg,abs_of_nonneg (sub_nonneg.mpr K_le)]
  simp [atEdge,projection,kernel,e,ec,neg_div,arcsin_neg]

theorem edge_congr {x y z X Y Z : ℝ} (ex : |x| = |X|) (ey : |y| = |Y|)
    (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) :
    atEdge p x y z = atEdge p X Y Z := by
  have ep : |y*z| = |Y*Z| := by rw [abs_mul,abs_mul,ey,ez]
  have ey' : y^2 = Y^2 := by rw [← sq_abs y,ey,sq_abs]
  have ez' : z^2 = Z^2 := by rw [← sq_abs z,ez,sq_abs]
  by_cases h : y*z = 0
  · have h' : Y*Z = 0 := abs_eq_zero.mp (by rw [← ep,h,abs_zero])
    have ht : atEdge p x y z = atEdge p x Y Z := by
      simp only [atEdge,projection,K,ey,ez,ey',ez',h,h']
    rw [ht]
    rcases abs_eq_abs.mp ex with ee|ee
    · rw [ee]
    · rw [ee,edge_even h']
  have hp : projection x y z = projection X Y Z := by
    unfold projection
    rw [ey',ez']
    congr 1
    apply mul_right_cancel₀ (abs_ne_zero.mpr h)
    have aux (a b : ℝ) : (if b < 0 then -(a-b) else a-b)*|b| = a*b-b^2 := by
      split
      · next hb => rw [abs_of_neg hb]; ring
      · next hb => rw [abs_of_nonneg (le_of_not_gt hb)]; ring
    rw [aux,ep,aux,← mul_assoc,← mul_assoc,e,mul_pow,mul_pow,ey',ez']
  simp only [atEdge,hp,K,ey,ez]

theorem ordered_congr {x y z X Y Z : ℝ} (ex : |x| = |X|) (ey : |y| = |Y|)
    (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) (h : OrderedBound p X Y Z) : OrderedBound p x y z := by
  unfold OrderedBound at *
  rw [edge_congr ex ey ez e,edge_congr ey ez ex (by linarith),
    edge_congr ez ex ey (by linarith)]
  simpa only [K,ex,ey,ez] using h

theorem diag_kernel (b : ℝ) : kernel p b b 1 = 1-p.f*D b := by
  simp only [kernel,arcsin_one,show π/2/h = 1 from div_self hpos.ne',abs_one,
    C,S,sub_self,abs_zero,sub_zero,weight,D_one]
  ring

theorem parallel_case {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : OrderedBound p x x 1 := by
  unfold OrderedBound
  rw [edge_symm x 1 x]
  unfold atEdge
  rw [K_one,(AllMeasures.kernel_parallel p _ _ ⟨K_nonneg,K_le⟩).2]
  by_cases ex : x = 1
  · rw [ex,K_one,(AllMeasures.kernel_parallel p _ _ ⟨zero_le_one,le_rfl⟩).2,D_one]
    norm_num
  have hp : 0 < 1-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx' ex)) (show 0 < 1+x by linarith)]
  have ep : projection 1 x x = 1 := by
    rw [projection, ite_eq_right (not_lt_of_ge (mul_self_nonneg _)),← sq, ← sq,
      sq_sqrt hp.le,div_self hp.ne']
  rw [ep,diag_kernel]
  linarith


theorem reduce_order (ordered : ∀ x y z : ℝ, |x| ≤ y → y ≤ z → z < 1 →
    0 ≤ gram x y z → OrderedBound p x y z) : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
      0 ≤ gram x y z → OrderedBound p x y z := by
  have step (x y z : ℝ) (hxy : |x| ≤ |y|) (hyz : |y| ≤ |z|) (hz : |z| ≤ 1)
      (hg : 0 ≤ gram x y z) : OrderedBound p x y z := by
    let X := if y*z < 0 then -x else x
    have hx : |x| = |X| := by unfold X; split <;> simp
    have ep : x*y*z = X * |y| * |z| := by
      rw [mul_assoc,mul_assoc X,← abs_mul]
      unfold X
      split
      · next h => rw [abs_of_neg h,neg_mul_neg]
      · next h => rw [abs_of_nonneg (le_of_not_gt h)]
    have eg : 0 ≤ gram X |y| |z| := by
      have e' : X^2 = x^2 := by rw [← sq_abs X,← hx,sq_abs]
      unfold gram at *
      rw [e',sq_abs,sq_abs]
      linarith
    apply ordered_congr hx (abs_abs _).symm (abs_abs _).symm ep
    rcases hz.eq_or_lt with rfl'|lt
    · rw [rfl'] at eg ⊢
      unfold gram at eg
      have e : X = |y| := by nlinarith [sq_nonneg (X-|y|)]
      rw [e]
      exact parallel_case (abs_nonneg _) (hyz.trans hz)
    · exact ordered _ _ _ (hx ▸ hxy) hyz lt eg
  intro x y z hx hy hz hg
  have cyc (a b c : ℝ) (e : OrderedBound p b c a) : OrderedBound p a b c := by unfold OrderedBound at *; linarith
  have rev (a b c : ℝ) (e : OrderedBound p a c b) : OrderedBound p a b c := by
    unfold OrderedBound at *
    rw [edge_symm a,edge_symm b,edge_symm c]
    linarith
  unfold gram at hg
  rcases le_total |x| |y| with hxy|hyx
  · rcases le_total |y| |z| with hyz|hzy
    · exact step _ _ _ hxy hyz hz hg
    rcases le_total |x| |z| with hxz|hzx
    · exact rev _ _ _ (step _ _ _ hxz hzy hy (by unfold gram; linarith))
    · exact cyc _ _ _ (cyc _ _ _ (step _ _ _ hzx hxy hy (by unfold gram; linarith)))
  · rcases le_total |x| |z| with hxz|hzx
    · exact rev _ _ _ (cyc _ _ _ (cyc _ _ _ (step _ _ _ hyx hxz hz (by unfold gram; linarith))))
    rcases le_total |y| |z| with hyz|hzy
    · exact cyc _ _ _ (step _ _ _ hyz hzx hx (by unfold gram; linarith))
    · exact rev _ _ _ (cyc _ _ _ (step _ _ _ hzy hyx hx (by unfold gram; linarith)))

theorem analytic_eq (p : Endpt) {b c t r : ℝ} {fp fo ft : Bool} (hbc : b ≤ c)
    (ep : (if fp then -(1-b-c) else 1-b-c) = |1-b-c|)
    (et : (if ft then -t else t) = |t|) (ht : t = arcsin r/h) (hr : |r| ≤ 1) :
    analytic p b c t fp fo ft = kernel p b c (if fo then -r else r) := by
  have es : weight p.f (1-c+b) = S p.f b c := by
    rw [S,abs_of_nonpos (sub_nonpos.mpr hbc),show 1 - -(b-c) = 1-c+b by ring]
  have er : sin (h*t) = r := by
    rw [ht,mul_div_cancel₀ _ hpos.ne',sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
  dsimp only [analytic]
  rw [es,ep,et,er,← P]
  cases fo <;> simp only [Bool.false_eq_true,↓reduceIte,ht,kernel,C,even,Endpt.A,
    base,arcsin_neg,neg_div,abs_neg,neg_sq] <;> ring

theorem signed_gap {i : ℕ} {u v w x y z : ℝ}
    (hxy : |x| ≤ y) (hyz : y ≤ z) (hz : z < 1) (hg : 0 ≤ gram x y z)
    (hm : Matches i u v w (K x) (K y) (K z) (decide (x < 0)))
    (cert : RealCheck p) : OrderedBound p x y z := by
  have hy₀ := (abs_nonneg _).trans hxy
  have hz₀ := hy₀.trans hyz
  have hx' := hxy.trans_lt (hyz.trans_lt hz)
  have hy' : |y| < 1 := by rw [abs_of_nonneg hy₀]; exact hyz.trans_lt hz
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz₀]
  have h₁ := K_mono (show |x| ≤ |y| by rwa [abs_of_nonneg hy₀])
  have h₂ := K_mono (show |y| ≤ |z| by rwa [abs_of_nonneg hy₀,abs_of_nonneg hz₀])
  have e := interpret hxy hyz hz hg hm
  obtain ⟨hi,hd,he,ea,eb,ec,ep₀,ep₁,ep₂⟩ := hm
  let pos := decide (y*z < x)
  have hp : i = 3 → pos = false := by
    intro ei
    have hn : x < 0 := by simpa [ei] using he.symm
    exact decide_eq_false (not_lt.mpr (hn.le.trans (mul_nonneg hy₀ hz₀)))
  rcases cert i hi pos hp u v w hd with ⟨_,hp',he'⟩|hs
  · exact False.elim (not_lt.mpr (e.2.2.2 he').le (of_decide_eq_true hp'))
  let ch := chart i u v w
  have et : (if !pos then -ch.t₀ else ch.t₀) = |ch.t₀| := by
    by_cases ht : y*z < x
    · simp [ch,pos,ht,e.1,abs_of_nonneg (div_nonneg (arcsin_nonneg.mpr
        (show 0 ≤ raw x y z from div_nonneg (sub_nonneg.mpr ht.le) (by positivity))) hpos.le)]
    · simp [ch,pos,ht,e.1,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (arcsin_nonpos.mpr (show raw x y z ≤ 0 from div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (not_lt.mp ht)) (by positivity))) hpos.le)]
  have ef₀ : (if decide (i ≥ 4) then -(1-K y-K z) else 1-K y-K z) = |1-K y-K z| :=
    by simpa using ep₀
  have ef₁ : (if decide (i ≥ 5) then -(1-K x-K z) else 1-K x-K z) = |1-K x-K z| :=
    by simpa using ep₁
  have ef₂ : (if decide (i ≥ 6) then -(1-K x-K y) else 1-K x-K y) = |1-K x-K y| :=
    by simpa using ep₂
  have ex := analytic_eq p (fo := false) h₂ ef₀ et e.1 (raw_bound hy' hz' hg)
  have ey := analytic_eq p (fo := i == 3) (ft := false) (h₁.trans h₂) ef₁
    (by simp [e.2.1,abs_of_nonneg (raw_nonneg hxy hz₀ hz.le)]) e.2.1
    (raw_bound hx' hz' (by unfold gram at *; linarith))
  have ez := analytic_eq p (fo := i == 3) (ft := false) h₁ ef₂
    (by simp [e.2.2.1,abs_of_nonneg (raw_nonneg (hxy.trans hyz) hy₀ (hyz.trans hz.le))])
    e.2.2.1 (raw_bound hx' hy' (by unfold gram at *; linarith))
  change ch.a = _ at ea
  change ch.b = _ at eb
  change ch.c = _ at ec
  change 0 ≤ gap p i pos ch at hs
  rw [gap,ea,eb,ec,ex,ey,ez,he] at hs
  unfold OrderedBound
  rw [edge_symm y z x]
  unfold atEdge
  rw [projection_sign hz₀ (hxy.trans hyz),
    projection_sign hy₀ hxy,
    show projection x y z = raw x y z by
      simp [projection,raw,not_lt.mpr (mul_nonneg hy₀ hz₀)]]
  simp only [Bool.false_eq_true,↓reduceIte] at hs
  linarith only [hs]

/-- All thirteen real certificates suffice for the signed scalar statement. -/
theorem certified_order (cert : RealCheck p) :
    ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → 0 ≤ gram x y z → OrderedBound p x y z := by
  apply reduce_order
  intro x y z hxy hyz hz hg
  have hy₀ := (abs_nonneg _).trans hxy
  have hz₀ := hy₀.trans hyz
  have hx' := hxy.trans_lt (hyz.trans_lt hz)
  have hy' : |y| < 1 := by rw [abs_of_nonneg hy₀]; exact hyz.trans_lt hz
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz₀]
  have h₁ := K_mono (show |x| ≤ |y| by rwa [abs_of_nonneg hy₀])
  have h₂ := K_mono (show |y| ≤ |z| by rwa [abs_of_nonneg hy₀,abs_of_nonneg hz₀])
  have ex : (if decide (x < 0) then -K x else K x) = arcsin x/h := by
    by_cases hn : x < 0
    · simp [K,hn,abs_of_neg hn,arcsin_neg,neg_div]
    · simp [K,hn,abs_of_nonneg (not_lt.mp hn)]
  have ht : K y + K z ≤ 1 + (if decide (x < 0) then -K x else K x) := by
    have e := side_triangle hx' hy' hz' hy₀ hyz hg
    rw [ex,K,K,abs_of_nonneg hy₀,abs_of_nonneg hz₀]
    unfold side at e
    apply le_of_mul_le_mul_left _ hpos
    linarith
  obtain ⟨i,u,v,w,hm⟩ := cover K_nonneg h₁ h₂ K_le ht
  exact signed_gap hxy hyz hz hg hm cert

theorem endpoint_slack (e : Bool) (cert : RealCheck (endpoint e)) :
    Slack (if e then 1 else 0) := by
  intro x y z hx hy hz hg
  have hh := certified_order cert x y z hx hy hz hg
  cases e <;> simpa [OrderedBound,endpoint,AllMeasures.pivot,interp,mix,atEdge] using hh

end FejesToth.AllMeasures.Verify
