import AngleSum.Bent.Model
import AngleSum.Sharp.Zeros
import AngleSum.AllMeasures.Soundness

/-! The exact zeros of `gap`. The finite rank term vanishes on every face, and to first order (second
order for three nearly parallel lines) at every corner, so all cancellations are those of
`AllMeasures`. -/
noncomputable section
namespace FejesToth.Bent
open Real Filter Topology FejesToth.Charts Enclosure AllMeasures.Verify
open Sharp (G q s G_zero G_one q_zero q_one s_zero s_one)
open Sharp (Van)

theorem V_zero : V 0 = 0 := by rw [V_eq (by norm_num)]; simp [q]
theorem V_one : V 1 = 0 := by rw [V_eq (by norm_num)]; simp [q]
theorem U_zero : U 0 = 0 := by rw [U, V_zero, mul_zero]
theorem U_one : U 1 = 0 := by rw [U, V_one, mul_zero]

/-- The inequality on a chart is the old one minus three finite rank terms. -/
theorem gap_split (i : ℕ) (pos : Bool) (v : Ch) : gap i pos v = AllMeasures.Verify.gap base i pos v -
    (extra v.b v.c v.t₀ false (!pos) + extra v.a v.c v.t₁ (i == 3) false +
      extra v.a v.b v.t₂ (i == 3) false) := by
  unfold gap full AllMeasures.Verify.gap
  ring

/-! Faces. -/

theorem extra_one (b t : ℝ) (fo ft : Bool) : extra b 1 t fo ft = 0 := by
  simp [extra, ex, ew, er, form, D_one, G_one, U_one, q_one, s_one, V_one]
theorem extra_zero_zero (t : ℝ) (fo ft : Bool) : extra 0 0 t fo ft = 0 := by
  simp [extra, ex, ew, er, form, D_zero, G_zero, U_zero, q_zero, s_zero, V_zero]
theorem extra_flat (b c : ℝ) (fo : Bool) : extra b c 1 fo false = 0 := by
  simp [extra, h, sin_pi_div_two]
theorem extra_flat' (b c : ℝ) (fo : Bool) : extra b c (-1) fo true = 0 := by
  simp [extra, h, sin_pi_div_two]
theorem extra_cross (c : ℝ) (fo ft : Bool) : extra 0 c 0 fo ft = 0 := by
  simp [extra, ex, form, D_zero, G_zero, U_zero]


def extras (i : ℕ) (pos : Bool) (v : Ch) := extra v.b v.c v.t₀ false (!pos) +
  extra v.a v.c v.t₁ (i == 3) false + extra v.a v.b v.t₂ (i == 3) false

theorem extras_repeated {i : ℕ} {pos : Bool} {v : Ch} (hc : v.c = 1)
    (h : v.b = 1 ∨ v.t₂ = 1) : extras i pos v = 0 := by
  unfold extras
  rw [hc, extra_one, extra_one]
  rcases h with h|h <;> rw [h]
  · rw [extra_one]; ring
  · rw [extra_flat]; ring

theorem extras_x (i : ℕ) (hi : i < 7) (pos : Bool) (y z : ℝ) : extras i pos (chart i 0 y z) = 0 := by
  apply extras_repeated
  · interval_cases i <;> norm_num [chart,Params.toCh,params]
    ring
  · by_cases h₆ : i = 6
    · subst i; left; norm_num [chart,Params.toCh,params]
    · right; interval_cases i <;> norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero] at *

theorem extras_z (pos : Bool) (x y : ℝ) : extras 6 pos (chart 6 x y 0) = 0 := by
  apply extras_repeated
  · norm_num [chart,Params.toCh,params]
    ring
  · right; norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero]

theorem extras_y (i : ℕ) (hi : 2 ≤ i) (hi' : i < 7) (x z : ℝ) :
    extras i false (chart i x 0 z) = 0 := by
  have hg : (chart i x 0 z).g = 0 := by
    interval_cases i <;> norm_num [chart,Params.toCh,params]
  have et₀ : (chart i x 0 z).t₀ = -1 := by rw [Ch.t₀,hg,slope_zero]
  have et₁ : (chart i x 0 z).t₁ = 1 := by rw [Ch.t₁,hg,slope_zero]
  have et₂ : (chart i x 0 z).t₂ = 1 := by rw [Ch.t₂,hg,mul_zero,slope_zero]
  rw [extras, et₀, et₁, et₂, Bool.not_false, extra_flat', extra_flat, extra_flat]
  ring

theorem extras_perp {i : ℕ} {x y z : ℝ} (pos : Bool) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : (i < 2 ∧ y = 0) ∨ (i = 3 ∧ y = 1)) : extras i pos (chart i x y z) = 0 := by
  have hi : i < 4 := by rcases hy with h|h <;> omega
  rcases hx.1.eq_or_lt with hx₀|hx₀
  · rw [← hx₀]; exact extras_x i (by omega) pos y z
  have ea : (params i x y z).a = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have eb : (params i x y z).b = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have ec : (params i x y z).c = 1-x := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have es := sides (show i < 7 by omega) x y z
  dsimp only at es
  simp only [ea,eb,neg_zero,ite_self,sub_zero,mul_one] at es
  have hc' : (params i x y z).c < 1 := by rw [ec]; linarith
  have hl : 0 < h*(1-(params i x y z).c) := mul_pos hpos (sub_pos.mpr hc')
  have hu : h*(1-(params i x y z).c) ≤ h :=
    mul_le_of_le_one_right hpos.le (by rw [ec]; linarith [hx.2])
  have hp : h+h+h*(1-(params i x y z).c) < 2*π := by unfold h at *; linarith [pi_pos]
  have hf : 0 < (params i x y z).f ∧ 0 ≤ (params i x y z).g ∧ 0 < (params i x y z).scale := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;>
      norm_num [params,hx₀]
  obtain ⟨e₀,e₁,_,_⟩ := angles es hl hu le_rfl (by linarith) hp hf.1 hf.2.1 hf.2.2
  have e : sim h h (h*(1-(params i x y z).c)) = 0 := by simp [sim,h,cos_pi_div_two]
  rw [e] at e₀ e₁
  change extra (params i x y z).b _ _ _ _ + extra (params i x y z).a _ _ _ _ +
    extra (params i x y z).a (params i x y z).b _ _ _ = 0
  rw [ea, eb]
  change extra 0 _ (params i x y z).toCh.t₀ _ _ + extra 0 _ (params i x y z).toCh.t₁ _ _ + _ = 0
  rw [e₀, e₁, extra_cross, extra_cross, extra_zero_zero]
  ring

/-! Corners. -/

open Sharp (Van.add Van.sub Van.mul Van.lmul Van.scale Van.jet Van.quad)

structure Side0 (b : ℝ → ℝ) : Prop where
  d : Van (fun t => D (b t))
  g : Van (fun t => G (b t))
  u : Van (fun t => U (b t))
  q : Van (fun t => q (b t))
  s : Van (fun t => s (b t))
  v : Van (fun t => V (b t))

theorem V_diff {x : ℝ} (hx : x = 0 ∨ x = 1) : DifferentiableAt ℝ V x := by
  have h : 32*q x+618/625 = 618/625 := by rcases hx with rfl|rfl <;> simp [q]
  have hq : DifferentiableAt ℝ (fun b => 32*q b+618/625) x := by unfold q; fun_prop
  have h1 : DifferentiableAt ℝ (fun b => √(32*q b+618/625)) x := hq.sqrt (by rw [h]; norm_num)
  have h2 := h1.fun_inv (by rw [h]; positivity)
  exact (((h2.pow 2).const_mul (618/625)).const_sub 1).const_mul (3/100)

theorem side0 {b : ℝ → ℝ} {x y : ℝ} (hb : Jet b x y) (hx : x = 0 ∨ x = 1) : Side0 b := by
  obtain ⟨hd, hg, hq, hs⟩ := Sharp.side0 hb hx
  have db := hb.der.differentiableAt
  have mk {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u x) (h0 : u 0 = 0) (h1 : u 1 = 0) :
      Van (fun t => u (b t)) :=
    ⟨_, by simp only [hb.val]; rcases hx with rfl|rfl <;> assumption,
      (DifferentiableAt.fun_comp' 0 (hb.val.symm ▸ hu) db).hasDerivAt⟩
  have hU : DifferentiableAt ℝ U x := by
    have h : DifferentiableAt ℝ (fun b : ℝ => 1-2*b) x := by fun_prop
    exact h.mul (V_diff hx)
  exact ⟨hd, hg, mk hU U_zero U_one, hq, hs, mk (V_diff hx) V_zero V_one⟩

variable {b c T : ℝ → ℝ} {x y z x' y' z' : ℝ} {ft : Bool}

/-- A quadratic form in vanishing functions vanishes to second order. -/
theorem form_parts {F₁ F₂ F₃ : ℝ → ℝ} (m11 m12 m13 m22 m23 m33 : ℝ)
    (b1 : Van fun t => F₁ (b t)) (b2 : Van fun t => F₂ (b t)) (b3 : Van fun t => F₃ (b t))
    (c1 : Van fun t => F₁ (c t)) (c2 : Van fun t => F₂ (c t)) (c3 : Van fun t => F₃ (c t)) :
    Jet (fun t => form F₁ F₂ F₃ m11 m12 m13 m22 m23 m33 (b t) (c t)) 0 0 ∧
      ∃ a, Second (fun t => form F₁ F₂ F₃ m11 m12 m13 m22 m23 m33 (b t) (c t)) a := by
  have k (m : ℝ) {a b : ℝ} := @continuousAt_const ℝ ℝ _ _ 0 m
  constructor
  · exact (((((((Jet.const m11).mul (b1.jet c1)).add ((Jet.const m12).mul ((b1.jet c2).add (b2.jet c1)))).add
      ((Jet.const m13).mul ((b1.jet c3).add (b3.jet c1)))).add ((Jet.const m22).mul (b2.jet c2))).add
      ((Jet.const m23).mul ((b2.jet c3).add (b3.jet c2)))).add ((Jet.const m33).mul (b3.jet c3))).cast
      (by ring) (by ring)
  · obtain ⟨_,h11⟩ := b1.quad c1
    obtain ⟨_,h12⟩ := b1.quad c2
    obtain ⟨_,h21⟩ := b2.quad c1
    obtain ⟨_,h13⟩ := b1.quad c3
    obtain ⟨_,h31⟩ := b3.quad c1
    obtain ⟨_,h22⟩ := b2.quad c2
    obtain ⟨_,h23⟩ := b2.quad c3
    obtain ⟨_,h32⟩ := b3.quad c2
    obtain ⟨_,h33⟩ := b3.quad c3
    refine ⟨_, ((((((h11.mul (v := fun _ => m11) continuousAt_const).add
      ((h12.add h21).mul (v := fun _ => m12) continuousAt_const)).add
      ((h13.add h31).mul (v := fun _ => m13) continuousAt_const)).add
      (h22.mul (v := fun _ => m22) continuousAt_const)).add
      ((h23.add h32).mul (v := fun _ => m23) continuousAt_const)).add
      (h33.mul (v := fun _ => m33) continuousAt_const)).congr (fun t => ?_) rfl⟩
    unfold form
    ring

private theorem ex_parts (B : Side0 b) (C : Side0 c) :
    Jet (fun t => ex (b t) (c t)) 0 0 ∧ ∃ a, Second (fun t => ex (b t) (c t)) a :=
  form_parts _ _ _ _ _ _ B.d B.g B.u C.d C.g C.u

private theorem er_parts (B : Side0 b) (C : Side0 c) :
    Jet (fun t => er (b t) (c t)) 0 0 ∧ ∃ a, Second (fun t => er (b t) (c t)) a :=
  form_parts _ _ _ _ _ _ B.q B.s B.v C.q C.s C.v

private theorem angle_parts (ht : Jet T z z') (hz : z = 0 ∨ z = if ft then -1 else 1) :
    Van (fun t => (if ft then -T t else T t) - sin (h*T t)^2) ∧ Van (fun t => T t - sin (h*T t)) := by
  have hS := ((Jet.const h).mul ht).sin
  refine ⟨⟨_, ((ht.sign ft).sub hS.sq).cast ?_ rfl⟩, ⟨_, (ht.sub hS).cast ?_ rfl⟩⟩
  · rcases hz with rfl|rfl <;> cases ft <;> simp [h]
  · rcases hz with rfl|rfl <;> cases ft <;> simp [h]

theorem extra_jet (hb : Jet b x x') (hc : Jet c y y') (ht : Jet T z z')
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = if ft then -1 else 1) (fo : Bool) :
    Jet (fun t => extra (b t) (c t) (T t) fo ft) 0 0 := by
  have B := side0 hb hx
  have C := side0 hc hy
  have one := Jet.const (1:ℝ)
  have hw : Van (fun t => ew (b t) (c t)) :=
    ((((Van.lmul (one.sub hb) C.d).add (B.d.mul (one.sub hc))).scale _).add
      (((Van.lmul (one.sub hb) C.g).add (B.g.mul (one.sub hc))).scale _)).add
      (((Van.lmul (one.sub hb) C.u).add (B.u.mul (one.sub hc))).scale _) |>.add
      ⟨_, (form_parts _ _ _ _ _ _ B.d B.g B.u C.d C.g C.u).1⟩
  obtain ⟨h₁,h₂⟩ := angle_parts ht hz
  have hS := ((Jet.const h).mul ht).sin
  exact (((hw.jet h₁).sub ((one.sub hS.sq).mul (ex_parts B C).1)).add
    ((Van.jet ⟨_, (er_parts B C).1⟩ h₂).sign fo)).cast (by simp) (by simp)

theorem extra_second (hb : Jet b 1 x') (hc : Jet c 1 y') (ht : Jet T z z')
    (hz : z = if ft then -1 else 1) (fo : Bool) :
    Second (fun t => extra (b t) (c t) (T t) fo ft) 0 := by
  have B := side0 hb (Or.inr rfl)
  have C := side0 hc (Or.inr rfl)
  have one := Jet.const (1:ℝ)
  have hb' : Van (fun t => 1-b t) := ⟨_,(one.sub hb).cast (by ring) rfl⟩
  have hc' : Van (fun t => 1-c t) := ⟨_,(one.sub hc).cast (by ring) rfl⟩
  obtain ⟨_,k₁⟩ := hb'.quad C.d
  obtain ⟨_,k₂⟩ := B.d.quad hc'
  obtain ⟨_,k₃⟩ := hb'.quad C.g
  obtain ⟨_,k₄⟩ := B.g.quad hc'
  obtain ⟨_,k₅⟩ := hb'.quad C.u
  obtain ⟨_,k₆⟩ := B.u.quad hc'
  obtain ⟨_,k₇⟩ := (form_parts (top.w11-709/730*(11/20)^2) top.w12 top.w13 top.w22 top.w23 top.w33
    B.d B.g B.u C.d C.g C.u).2
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := angle_parts ht (Or.inr hz)
  have hS := one.sub ((Jet.const h).mul ht).sin.sq
  have hw := ((((k₁.add k₂).mul (v := fun _ => 709/730*(11/20)-top.w1) continuousAt_const).add
    ((k₃.add k₄).mul (v := fun _ => -top.w2) continuousAt_const)).add
    ((k₅.add k₆).mul (v := fun _ => -top.w3) continuousAt_const)).add k₇ |>.prod_zero
      h₁.der.continuousAt h₁.val
  obtain ⟨_,kx⟩ := (ex_parts B C).2
  obtain ⟨_,kr⟩ := (er_parts B C).2
  have hx := kx.prod_zero hS.der.continuousAt (by
    simp only [ht.val, hz]; cases ft <;> simp [h])
  have hr := kr.prod_zero h₂.der.continuousAt h₂.val
  have hs : Second (fun t => if fo then -(er (b t) (c t)*(T t-sin (h*T t))) else
      er (b t) (c t)*(T t-sin (h*T t))) 0 := by
    cases fo
    · exact hr
    · exact (hr.zero_mul (v := fun _ => -1) continuousAt_const).congr (by intro t; simp) rfl
  apply ((hw.sub hx).add hs).congr _ (by ring)
  intro t
  unfold extra ew
  ring

/-! The jets of the coordinates and the three angles at each corner. The computations are those of
`AllMeasures.Corners`. -/

theorem extras_jet {V : ℝ → Ch} {i : ℕ} {pos : Bool} {a b c r s u : ℝ} {a' b' c' r' s' u' : ℝ}
    (ja : Jet (fun t => (V t).a) a a') (jb : Jet (fun t => (V t).b) b b')
    (jc : Jet (fun t => (V t).c) c c') (jr : Jet (fun t => (V t).t₀) r r')
    (js : Jet (fun t => (V t).t₁) s s') (ju : Jet (fun t => (V t).t₂) u u')
    (ha : a = 0) (hb : b = 0) (hc : c = 0 ∨ c = 1) (hr : r = 0) (hs : s = 0) (hu : u = 0 ∨ u = 1) :
    Jet (fun t => extras i pos (V t)) 0 0 :=
  (((extra_jet jb jc jr (Or.inl hb) hc (Or.inl hr) false).add
    (extra_jet ja jc js (Or.inl ha) hc (Or.inl hs) (i == 3))).add
    (extra_jet (ft := false) ja jb ju (Or.inl ha) (Or.inl hb) (by simpa using hu) (i == 3))).cast
      (by ring) (by ring)

set_option maxHeartbeats 600000 in
theorem extras_orthogonal {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c e : ℝ}
    (hi : i < 2 ∨ i = 3) (hx : Jet x 1 a) (hy : Jet y (if i = 3 then 1 else 0) b) (hz : Jet z c e) :
    Jet (fun t => extras i pos (chart i (x t) (y t) (z t))) 0 0 := by
  let v := fun t => params i (x t) (y t) (z t)
  have dx := hx.der.differentiableAt
  have dy := hy.der.differentiableAt
  have dz := hz.der.differentiableAt
  have ev : (v 0).a = 0 ∧ (v 0).b = 0 ∧ (v 0).c = 0 := by
    have hi' : i < 4 := by omega
    simp only [v,hx.val,hy.val]; interval_cases i <;> norm_num [params]; omega
  have dv : DifferentiableAt ℝ (fun t => (v t).a) 0 ∧
      DifferentiableAt ℝ (fun t => (v t).b) 0 ∧ DifferentiableAt ℝ (fun t => (v t).c) 0 := by
    have hi' : i < 4 := by omega
    unfold v; interval_cases i <;> norm_num [params] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨u,hu⟩ := jet_exists (v := fun t => (v t).a) ev.1 dv.1
  obtain ⟨r,hr⟩ := jet_exists (v := fun t => (v t).b) ev.2.1 dv.2.1
  obtain ⟨s,hs⟩ := jet_exists (v := fun t => (v t).c) ev.2.2 dv.2.2
  have hu' := (hu.sign (i == 3)).cast (x := 0) (by simp) rfl
  have hf : ∀ᶠ t in 𝓝 0, 0 < (v t).f := by
    change ∀ᶠ t in 𝓝 0, 0 < if i == 6 then z t else x t
    simpa [show i ≠ 6 by omega] using
      (hx.der.continuousAt.eventually (Ioi_mem_nhds (show 0 < x 0 by rw [hx.val]; norm_num)))
  have hg : ∀ᶠ t in 𝓝 0, 0 < (v t).g := by
    rcases hi with h₂|h₃
    · simp [v,params,h₂]
    · simpa [v,params,h₃] using
        (hy.der.continuousAt.eventually (Ioi_mem_nhds (show 0 < y 0 by simp [hy.val,h₃])))
  have hscale : ∀ᶠ t in 𝓝 0, 0 < (v t).scale := by simp [v,params,show i ≠ 6 by omega]
  obtain ⟨ht₀,ht₁,ht₂⟩ := o_angles (v := v) hu' hr hs hf hg hscale
    (fun t => sides (by omega : i < 7) (x t) (y t) (z t))
  exact extras_jet (V := fun t => (v t).toCh) hu hr hs ht₀ ht₁ ht₂ rfl rfl (Or.inl rfl) rfl rfl
    (Or.inl rfl)

theorem extras_corner {i : ℕ} {pos : Bool} {v : ℝ → Params} {a b c k q' : ℝ} (hv : Regular v)
    (ha : Jet (fun t => (v t).a) 0 a) (hb : Jet (fun t => (v t).b) 0 b)
    (hc : Jet (fun t => (v t).c) 1 c)
    (hp : (v 0).P = 1) (hq : (v 0).Q = q') (hh : (v 0).H = q') (hq' : 0 < q')
    (hf : Jet (fun t => (v t).f) 0 k) (hg : (v 0).g = 1) (hr : (v 0).scale = 1) :
    Jet (fun t => extras i pos (v t).toCh) 0 0 := by
  have e : sinc h = h⁻¹ := by
    rw [sinc_of_ne_zero hpos.ne',show sin h = 1 from sin_pi_div_two,one_div]
  have h₀ : (v 0).f = 0 := hf.val
  obtain ⟨⟨_,hs⟩,⟨_,hr'⟩,ht⟩ := repeated_angles hv.smooth
    (by simp [Params.toCh,hp,hr,e]) (by simp [Params.toCh,Params.s,hp,h₀,hr,e])
    (by simp [Params.toCh,hq,h₀]) (by simp [Params.toCh,hh,h₀]) hq' hf hg
  exact extras_jet (V := fun t => (v t).toCh) ha hb hc hs hr' ht rfl rfl (Or.inr rfl) rfl rfl
    (Or.inr rfl)

/-- The corners where the x-coordinate is 0 in charts 0, 1, 4 and 5. -/
theorem extras_repeat {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c r w : ℝ} (hx : Jet x 0 a)
    (hy : Jet y r b) (hz : Jet z w c)
    (hi : (i < 2 ∧ r ≤ 1 ∧ w = 1) ∨ (i = 4 ∧ r = 1) ∨ (i = 5 ∧ r = 1 ∧ w = 0)) :
    Jet (fun t => extras i pos (chart i (x t) (y t) (z t))) 0 0 := by
  have hv := regular i (by omega) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have dx := hx.der.differentiableAt
  have dy := hy.der.differentiableAt
  have dz := hz.der.differentiableAt
  let v := fun t => params i (x t) (y t) (z t)
  have ev : (v 0).a = 0 ∧ (v 0).b = 0 ∧ (v 0).c = 1 := by
    simp only [v,hx.val,hy.val,hz.val]
    rcases hi with ⟨h,_,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · interval_cases i <;> norm_num [params]
    · norm_num [params]
    · norm_num [params]
  have dv : DifferentiableAt ℝ (fun t => (v t).a) 0 ∧
      DifferentiableAt ℝ (fun t => (v t).b) 0 ∧ DifferentiableAt ℝ (fun t => (v t).c) 0 := by
    have hi' : i < 6 := by omega
    unfold v; interval_cases i <;> norm_num [params] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨_,ja⟩ := jet_exists (v := fun t => (v t).a) ev.1 dv.1
  obtain ⟨_,jb⟩ := jet_exists (v := fun t => (v t).b) ev.2.1 dv.2.1
  obtain ⟨_,jc⟩ := jet_exists (v := fun t => (v t).c) ev.2.2 dv.2.2
  rcases hi with ⟨h,hr,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine extras_corner (v := v) (k := a) (q' := 1/2-1/4*r) hv ja jb jc ?_ ?_ ?_ (by linarith) ?_ ?_ ?_
    all_goals simp only [v]
    all_goals interval_cases i <;> norm_num [params,hx.val,hy.val,hz.val]
    all_goals first | exact hx | ring
  · refine extras_corner (v := v) (k := a) (q' := 1/4) hv ja jb jc ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
    all_goals norm_num [v,params,hx.val,hy.val,hz.val]
    exact hx
  · refine extras_corner (v := v) (k := a) (q' := 1/4) hv ja jb jc ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
    all_goals norm_num [v,params,hx.val,hy.val,hz.val]
    exact hx

theorem extras_triple {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 0 b) (hz : Jet z 1 c) :
    Second (fun t => extras 6 false (chart 6 (x t) (y t) (z t))) 0 := by
  let v := fun t => params 6 (x t) (y t) (z t)
  have dx := hx.der.differentiableAt
  have dy := hy.der.differentiableAt
  have dz := hz.der.differentiableAt
  have hv := (regular 6 (by decide) dx dy dz).smooth
  obtain ⟨_,ht,hu,hw⟩ := triple_angles (w := fun t => (v t).toCh) hv (by
    norm_num [v,params,Params.toCh,hx.val,hy.val,hz.val])
    (by norm_num [v,params,Params.toCh,Params.s,hx.val,hy.val,hz.val])
    (by norm_num [v,params,Params.toCh,hx.val,hy.val,hz.val])
    (by norm_num [v,params,Params.toCh,hx.val,hy.val,hz.val]) hz.val hy
  have ev : (v 0).a = 1 ∧ (v 0).b = 1 ∧ (v 0).c = 1 := by
    norm_num [v,params,hx.val,hy.val,hz.val]
  have dv : DifferentiableAt ℝ (fun t => (v t).a) 0 ∧
      DifferentiableAt ℝ (fun t => (v t).b) 0 ∧ DifferentiableAt ℝ (fun t => (v t).c) 0 := by
    unfold v; norm_num [params]; exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨_,ja⟩ := jet_exists (v := fun t => (v t).a) ev.1 dv.1
  obtain ⟨_,jb⟩ := jet_exists (v := fun t => (v t).b) ev.2.1 dv.2.1
  obtain ⟨_,jc⟩ := jet_exists (v := fun t => (v t).c) ev.2.2 dv.2.2
  exact (((extra_second (ft := true) jb jc ht (by simp) false).add
    (extra_second (ft := false) ja jc hu (by simp) false)).add
    (extra_second (ft := false) ja jb hw (by simp) false)).congr (fun t => rfl) (by ring)

theorem extras_limit {i d m n : ℕ} {pos : Bool} {B : Trial.Box} {p : Pt} (hg : Grid d B)
    (hin : Inward (Trial.face B.x) (Trial.face B.y) (Trial.face B.z) p)
    (h : Corner i pos (Trial.face B.x) (Trial.face B.y) (Trial.face B.z) m n) :
    Tendsto (fun t : ℝ => extras i pos (realChart i B (travel m p t)) / t^n) (𝓝[>] 0) (𝓝 0) := by
  cases h with
  | o hx hy he =>
    have ey : origin B.y = if i = 3 then 1 else 0 := by
      rcases hy with ⟨hi,hy⟩|⟨rfl,hy⟩
      · simp [at_zero hy,show i ≠ 3 by omega]
      · simp [at_one hy]
    have e := extras_orthogonal (pos := pos) (hy.imp And.left And.left) (ray_jet _ p.1 (at_one hx))
      (ray_jet _ p.2.1 ey) (Jet.const (value B.z p.2.2))
    simpa only [pow_one] using! e.lim
  | o' hx hi hy hz =>
    have e := extras_orthogonal (i := i) (pos := pos) (Or.inl hi)
      (ray_jet _ p.1 (at_one hx)) (ray_jet B.y p.2.1 (by simp [at_zero hy,show i ≠ 3 by omega]))
      (ray_jet _ p.2.2 (at_zero hz))
    simpa only [pow_one] using! e.lim
  | l hx hi hz =>
    have hy := value_range hg.2.1 (t := p.2.1) ⟨hin.1.2.1,hin.2.2.1⟩
    have e := extras_repeat (i := i) (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (Jet.const (value B.y p.2.1)) (ray_jet _ p.2.2 (at_one hz)) (Or.inl ⟨hi,hy.2,rfl⟩)
    simpa only [pow_one] using! e.lim
  | l4 hx hi hy =>
    have e := extras_repeat (i := i) (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (Jet.const (value B.z p.2.2)) (Or.inr (Or.inl ⟨hi,rfl⟩))
    simpa only [pow_one] using! e.lim
  | l5 hx hi hy hz =>
    have e := extras_repeat (i := i) (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (ray_jet _ p.2.2 (at_zero hz)) (Or.inr (Or.inr ⟨hi,rfl,rfl⟩))
    simpa only [pow_one] using! e.lim
  | j hx hi hy hz he =>
    subst i pos
    exact extras_triple (ray_jet _ p.1 (at_zero hx)) (ray_jet _ p.2.1 (at_zero hy))
      (ray_jet _ p.2.2 (at_one hz))

open Trial (face)

theorem extras_zeros {i d : ℕ} {pos : Bool} {b : Trial.Box} (hi : i < 7) (hg : Grid d b) :
    (boxFaces i pos b).Zeros (fun x => extras i pos (realChart i b x)) := by
  constructor
  · intro p _ hx he
    have hx' : face b.x = 1 := by simpa [boxFaces,faces] using hx
    have e : value b.x p.1 = 0 := by simp [value,he,at_zero hx']
    simp only [realChart,e]
    exact extras_x i hi pos _ _
  · intro p hin hy he
    have hy' : ((i < 2 ∧ face b.y = 1) ∨ (i = 3 ∧ face b.y = 2)) ∨
        (2 ≤ i ∧ face b.y = 1 ∧ pos = false) := by
      simpa [boxFaces,faces,and_assoc] using hy
    simp only [realChart]
    rcases hy' with h|⟨h,hy',rfl⟩
    · apply extras_perp pos (value_range hg.1 ⟨hin.1.1,hin.2.1⟩)
      rcases h with ⟨h,hy'⟩|⟨h,hy'⟩
      · exact Or.inl ⟨h,by simp [value,he,at_zero hy']⟩
      · exact Or.inr ⟨h,by simp [value,he,at_one hy']⟩
    · rw [show value b.y p.2.1 = 0 by simp [value,he,at_zero hy']]
      exact extras_y i h hi _ _
  · intro p _ hz he
    obtain ⟨rfl,hz'⟩ : i = 6 ∧ face b.z = 1 := by simpa [boxFaces,faces] using hz
    simp only [realChart,show value b.z p.2.2 = 0 by simp [value,he,at_zero hz']]
    exact extras_z pos _ _
  · intro hm p hin
    exact extras_limit hg hin (corner hm)

theorem zeros : Zeros := by
  intro i d pos b hi hp hg
  have h₀ := AllMeasures.Verify.zeros base hi hp hg
  have h₁ := extras_zeros (pos := pos) hi hg
  have e : boxGap i pos b = fun x => AllMeasures.Verify.boxGap base i pos b x -
      extras i pos (realChart i b x) := funext fun x => gap_split i pos _
  rw [e]
  refine ⟨fun p h h' h'' => ?_, fun p h h' h'' => ?_, fun p h h' h'' => ?_, fun h p h' => ?_⟩
  · simp only [h₀.x p h h' h'', h₁.x p h h' h'', sub_zero]
  · simp only [h₀.y p h h' h'', h₁.y p h h' h'', sub_zero]
  · simp only [h₀.z p h h' h'', h₁.z p h h' h'', sub_zero]
  · simpa only [sub_div, sub_zero] using (h₀.limit h p h').sub (h₁.limit h p h')

end FejesToth.Bent
