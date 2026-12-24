import AngleSum.Sharp.Lines
import AngleSum.Sharp.Model
import AngleSum.Sharp.Zeros
import AngleSum.AllMeasures.Interpret

/-! The kernel of any row is `Pivotal`, and the integer test gives the inequality of dimension 38 for
three arbitrary lines. -/
noncomputable section
namespace FejesToth.Sharp
open Real FejesToth.Charts

theorem S0_swap (b c : ℝ) : S0 b c = S0 c b := by unfold S0; rw [abs_sub_comm b c, sub_right_comm 1 b c]

theorem S0_zero {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) : S0 0 c = 0 := by
  unfold S0
  rw [zero_sub, abs_neg, sub_zero, abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hc.2)]; ring

theorem S0_one {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) : S0 1 c = 0 := by
  unfold S0
  rw [sub_self, zero_sub, abs_neg, abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hc.2)]; ring

theorem kernel_one (p : Row) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    p.kernel 1 c r = c + p.f/2*D c := by
  have eC : AllMeasures.C p.f 1 c = 0 := by rw [cross_C, S0_one hc]; simp [s]
  have eR : p.R 1 c = 0 := by unfold Row.R; rw [S0_one hc]; simp [s, q]
  have eS : AllMeasures.S p.f 1 c = AllMeasures.weight p.f c := by
    unfold AllMeasures.S; rw [abs_of_nonneg (sub_nonneg.mpr hc.2), sub_sub_cancel]
  have eP : AllMeasures.P p.f 1 c = AllMeasures.weight p.f c := by
    unfold AllMeasures.P; rw [sub_self, zero_sub, abs_neg, abs_of_nonneg hc.1]
  unfold Row.kernel Row.E Row.W
  simp only [eC, eR, eS, eP, D_one, G_one, AllMeasures.weight]
  ring

theorem pivotal (p : Row) : Pivotal p.kernel where
  swap b c r := by
    have e : AllMeasures.S p.f b c = AllMeasures.S p.f c b := by
      unfold AllMeasures.S; rw [abs_sub_comm]
    have e' : AllMeasures.P p.f b c = AllMeasures.P p.f c b := by
      unfold AllMeasures.P; rw [sub_right_comm]
    unfold Row.kernel Row.E Row.W Row.R AllMeasures.C
    rw [e, e', S0_swap]
    ring
  flip c hc r := by
    have eC : AllMeasures.C p.f 0 c = 0 := by rw [cross_C, S0_zero hc]; simp [s]
    have eR : p.R 0 c = 0 := by unfold Row.R; rw [S0_zero hc]; simp [s, q]
    simp only [Row.kernel, eC, eR, arcsin_neg, neg_div, abs_neg, neg_sq, zero_mul]
  one c hc := by
    intro r r'
    rw [kernel_one p hc, kernel_one p hc]
  diag b hb := by
    have h2 : p.kernel b b 1 = 1 - p.f*D b := by
      simp only [Row.kernel, arcsin_one, show π/2/h = 1 from div_self hpos.ne', abs_one,
        AllMeasures.C, AllMeasures.S, sub_self, abs_zero, sub_zero, AllMeasures.weight,
        D_one]
      ring
    rw [kernel_one p hb, h2]
    linarith

theorem signed_gap {i : ℕ} {u v w x y z : ℝ}
    (hxy : |x| ≤ y) (hyz : y ≤ z) (hz : z < 1) (hg : 0 ≤ gram x y z)
    (hm : Matches i u v w (K x) (K y) (K z) (decide (x < 0)))
    (cert : RealCheck) : Ordered top.kernel x y z := by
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
  have ex := full_eq (fo := false) h₂ ef₀ et e.1 (raw_bound hy' hz' hg)
  have ey := full_eq (fo := i == 3) (ft := false) (h₁.trans h₂) ef₁
    (by simp [e.2.1,abs_of_nonneg (raw_nonneg hxy hz₀ hz.le)]) e.2.1
    (raw_bound hx' hz' (by unfold gram at *; linarith))
  have ez := full_eq (fo := i == 3) (ft := false) h₁ ef₂
    (by simp [e.2.2.1,abs_of_nonneg (raw_nonneg (hxy.trans hyz) hy₀ (hyz.trans hz.le))])
    e.2.2.1 (raw_bound hx' hy' (by unfold gram at *; linarith))
  change ch.a = _ at ea
  change ch.b = _ at eb
  change ch.c = _ at ec
  change 0 ≤ gap i pos ch at hs
  rw [gap,ea,eb,ec,ex,ey,ez,he] at hs
  unfold Ordered
  rw [edge_symm (pivotal top) y z x]
  unfold edge
  rw [projection_sign hz₀ (hxy.trans hyz),
    projection_sign hy₀ hxy,
    show projection x y z = raw x y z by
      simp [projection,raw,not_lt.mpr (mul_nonneg hy₀ hz₀)]]
  simp only [Bool.false_eq_true,↓reduceIte] at hs
  linarith only [hs]

/-- The thirteen covers give the inequality of dimension 38 for three arbitrary lines. -/
theorem top_slack (roots : Roots) : top.Slack := by
  have cert := real_check zeros roots
  refine lines_of (pivotal top) ?_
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

end FejesToth.Sharp
