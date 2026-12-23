import AngleSum.Checker.ChartCover
import AngleSum.Checker.ChartSymmetry

/-! Interpretation of a certified branch as the slack of the scalar inequality. -/
noncomputable section
namespace FejesToth.Charts
open Real

def raw (x y z : ℝ) := (x-y*z)/(√(1-y^2)*√(1-z^2))

theorem raw_bound {x y z : ℝ} (hy : |y| < 1) (hz : |z| < 1) (hg : 0 ≤ gram x y z) :
    |raw x y z| ≤ 1 := by
  have ey : 0 < 1-y^2 := by nlinarith [abs_lt.mp hy |>.1,abs_lt.mp hy |>.2]
  have ez : 0 < 1-z^2 := by nlinarith [abs_lt.mp hz |>.1,abs_lt.mp hz |>.2]
  rw [raw,abs_div,abs_of_pos (by positivity : 0 < √(1-y^2)*√(1-z^2)),div_le_one (by positivity)]
  have e : |x-y*z|^2 ≤ (√(1-y^2)*√(1-z^2))^2 := by
    rw [sq_abs,mul_pow,sq_sqrt ey.le,sq_sqrt ez.le]
    unfold gram at hg
    linarith
  exact le_of_sq_le_sq e (by positivity)

theorem pivot_eq {b c t r : ℝ} {fp fo ft : Bool} (hbc : b ≤ c)
    (ep : (if fp then -(1-b-c) else 1-b-c) = |1-b-c|)
    (et : (if ft then -t else t) = |t|) (ht : t = arcsin r/h) (hr : |r| ≤ 1) :
    pivot b c t fp fo ft = kernel b c (if fo then -r else r) := by
  have es : w (1-c+b) = S₀ b c := by
    rw [S₀,abs_of_nonpos (sub_nonpos.mpr hbc),show 1 - -(b-c) = 1-c+b by ring]
  have er : sin (h*t) = r := by
    rw [ht,mul_div_cancel₀ _ hpos.ne',sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
  dsimp only [pivot]
  rw [es,ep,et,er,← P,show 1/2*(S₀ b c-P b c) = C b c by rw [C]; ring]
  cases fo
  · simp only [Bool.false_eq_true,↓reduceIte,ht,kernel_normal _ _ _ hr]
  · simp only [↓reduceIte,kernel_normal _ _ _ (show |-r| ≤ 1 by simpa),
      arcsin_neg,neg_div,abs_neg,neg_sq,ht]
    ring

def side (x : ℝ) := h*(1-arcsin x/h)

theorem cos_side {x : ℝ} (hx : |x| ≤ 1) : cos (side x) = x := by
  rw [side,mul_sub,mul_one,mul_div_cancel₀ _ hpos.ne',h,cos_pi_div_two_sub,
    sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2]

theorem sin_side (x : ℝ) : sin (side x) = √(1-x^2) := by
  rw [side,mul_sub,mul_one,mul_div_cancel₀ _ hpos.ne',h,sin_pi_div_two_sub,cos_arcsin]

theorem sim_side {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    sim (side x) (side y) (side z) = arcsin (raw x y z)/h := by
  rw [sim,cos_side hx,cos_side hy,cos_side hz,sin_side,sin_side,raw]

theorem side_mono {x y : ℝ} (hxy : x ≤ y) : side y ≤ side x :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (arcsin_le_arcsin hxy) hpos.le) _) hpos.le

theorem side_triangle {x y z : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hz : |z| < 1)
    (h0 : 0 ≤ y) (hyz : y ≤ z) (hg : 0 ≤ gram x y z) :
    side x ≤ side y + side z := by
  have hz' : 0 < side z := mul_pos hpos
    (sub_pos.mpr ((div_lt_one hpos).mpr (arcsin_lt_pi_div_two.mpr (abs_lt.mp hz).2)))
  have hx' : side x ≤ π := by
    rw [side,mul_sub,mul_one,mul_div_cancel₀ _ hpos.ne',h]
    linarith [neg_pi_div_two_le_arcsin x]
  by_contra! he
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith [side_mono hyz]) hx' he
  rw [cos_side hx.le,cos_add,cos_side hy.le,cos_side hz.le,sin_side,sin_side] at hc
  have he' := (abs_le.mp (raw_bound hy hz hg)).1
  have ey : 0 < 1-y^2 := by nlinarith [abs_lt.mp hy |>.2]
  have ez : 0 < 1-z^2 := by nlinarith [abs_lt.mp hz |>.2]
  rw [raw, le_div_iff₀ (by positivity)] at he'
  linarith

theorem interpret {i : ℕ} {u v w x y z : ℝ}
    (hxy : |x| ≤ y) (hyz : y ≤ z) (hz : z < 1) (hg : 0 ≤ gram x y z)
    (hm : Matches i u v w (K x) (K y) (K z) (decide (x < 0))) :
    let ch := chart i u v w
    ch.t₀ = arcsin (raw x y z)/h ∧ ch.t₁ = arcsin (raw y x z)/h ∧
      ch.t₂ = arcsin (raw z x y)/h ∧
      (0 < ch.p*ch.q-ch.s*ch.H*ch.g^2 → x < y*z) := by
  obtain ⟨hi,hd,he,ea,eb,ec,_⟩ := hm
  have hy₀ := (abs_nonneg _).trans hxy
  have hz₀ := hy₀.trans hyz
  have hx' := hxy.trans_lt (hyz.trans_lt hz)
  have hy' : |y| < 1 := by rw [abs_of_nonneg hy₀]; exact hyz.trans_lt hz
  have hz' : |z| < 1 := by rwa [abs_of_nonneg hz₀]
  have es := sides hi u v w
  dsimp only at es
  have ex : (if i == 3 then -(params i u v w).a else (params i u v w).a) = arcsin x/h := by
    rw [ea,he,K]
    by_cases h : x < 0
    · simp [h,abs_of_neg h,arcsin_neg,neg_div]
    · simp [h,abs_of_nonneg (not_lt.mp h)]
  rw [ex,eb,ec, K, K,abs_of_nonneg hy₀,abs_of_nonneg hz₀] at es
  change Sides (params i u v w) (side x) (side y) (side z) at es
  have hc : 0 < side z := mul_pos hpos
    (sub_pos.mpr ((div_lt_one hpos).mpr (arcsin_lt_pi_div_two.mpr hz)))
  have hbc := side_mono hyz
  have hab := side_mono ((le_abs_self _).trans hxy)
  have ht := side_triangle hx' hy' hz' hy₀ hyz hg
  have hs : side x + side y + side z < 2*π := by
    have h₁ : side x < π := by
      rw [side,mul_sub,mul_one,mul_div_cancel₀ _ hpos.ne',h]
      have h₂ := arcsin_lt_pi_div_two.mpr (show -x < 1 by linarith [(abs_lt.mp hx').1])
      rw [arcsin_neg] at h₂
      linarith
    have h₂ := side_mono hy₀
    have e₀ : side 0 = π/2 := by simp [side,h]
    linarith
  have hr : 0 < (params i u v w).scale := by
    have hn : (params i u v w).scale ≠ 0 := by
      intro he'
      have hp := es.perimeter
      rw [he',mul_zero,zero_mul,mul_zero] at hp
      linarith
    exact lt_of_le_of_ne (by change 0 ≤ if i == 6 then u else (1:ℝ)
                             split <;> first | exact hd.1.1 | norm_num) hn.symm
  have hf : 0 < (params i u v w).f := by
    have hn : (params i u v w).f ≠ 0 := by
      intro he'
      have hp := es.first
      have hq := es.second
      simp only [he',zero_mul,mul_zero] at hp hq
      linarith [es.perimeter]
    exact lt_of_le_of_ne (by change 0 ≤ if i == 6 then w else u
                             split <;> first | exact hd.1.1 | exact hd.2.2.1.1) hn.symm
  have hg' : 0 ≤ (params i u v w).g := by
    change 0 ≤ if i < 2 then (1:ℝ) else v
    split <;> first | exact hd.2.1.1 | norm_num
  have e := angles es hc hbc hab ht hs hf hg' hr
  rw [sim_side hx'.le hy'.le hz'.le,sim_side hy'.le hx'.le hz'.le,
    sim_side hz'.le hx'.le hy'.le,cos_side hx'.le,cos_side hy'.le,cos_side hz'.le] at e
  exact e

theorem projection_sign {a b c : ℝ} (hc : 0 ≤ c)
    (hbc : |b| ≤ c) :
    projection a b c = (if decide (b < 0) then -raw a b c else raw a b c) := by
  by_cases hb : b < 0
  · have hc' := lt_of_lt_of_le (abs_pos.mpr hb.ne) hbc
    simp [projection,raw,hb,mul_neg_of_neg_of_pos hb hc']; ring
  · simp [projection,raw,hb,not_lt.mpr (mul_nonneg (not_lt.mp hb) hc)]

theorem raw_nonneg {a b c : ℝ} (hab : |b| ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ arcsin (raw a b c)/h := by
  apply div_nonneg _ hpos.le
  apply arcsin_nonneg.mpr
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hc).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hc').trans hab))

theorem signed_slack {i : ℕ} {u v w x y z : ℝ}
    (hxy : |x| ≤ y) (hyz : y ≤ z) (hz : z < 1) (hg : 0 ≤ gram x y z)
    (hm : Matches i u v w (K x) (K y) (K z) (decide (x < 0)))
    (cert : Certified) : Good x y z := by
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
  have ex := pivot_eq (fo := false) h₂ ef₀ et e.1 (raw_bound hy' hz' hg)
  have ey := pivot_eq (fo := i == 3) (ft := false) (h₁.trans h₂) ef₁
    (by simp [e.2.1,abs_of_nonneg (raw_nonneg hxy hz₀ hz.le)]) e.2.1
    (raw_bound hx' hz' (by unfold gram at *; linarith))
  have ez := pivot_eq (fo := i == 3) (ft := false) h₁ ef₂
    (by simp [e.2.2.1,abs_of_nonneg (raw_nonneg (hxy.trans hyz) hy₀ (hyz.trans hz.le))])
    e.2.2.1 (raw_bound hx' hy' (by unfold gram at *; linarith))
  change ch.a = _ at ea
  change ch.b = _ at eb
  change ch.c = _ at ec
  change 0 ≤ slack i pos ch at hs
  rw [slack,ea,eb,ec,ex,ey,ez,he] at hs
  unfold Good
  rw [pivot_symm y z x]
  unfold FejesToth.pivot
  rw [projection_sign hz₀ (hxy.trans hyz),
    projection_sign hy₀ hxy,
    show projection x y z = raw x y z by
      simp [projection,raw,not_lt.mpr (mul_nonneg hy₀ hz₀)]]
  simp only [Bool.false_eq_true,↓reduceIte] at hs
  linarith only [hs]

/-- All thirteen real certificates suffice for the signed scalar statement. -/
theorem certified_I (cert : Certified) : FejesToth.I := by
  apply reduction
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
  exact signed_slack hxy hyz hz hg hm cert

end FejesToth.Charts
