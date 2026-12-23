import AngleSum.AllMeasures.Differential
import AngleSum.Checker.ChartL

/-! Apply the first differentials to the coordinates of the O and L corners. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real Filter Topology FejesToth.Charts

set_option maxHeartbeats 600000 in
theorem orthogonal_corner (p : Endpt) {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c e : ℝ}
    (hi : i < 2 ∨ i = 3) (hp : i = 3 → pos = false)
    (hx : Jet x 1 a) (hy : Jet y (if i = 3 then 1 else 0) b) (hz : Jet z c e)
    (hc : pos = false → i < 2 → c = 0) :
    Jet (fun t => gap p i pos (chart i (x t) (y t) (z t))) 0 0 := by
  let v := fun t => params i (x t) (y t) (z t)
  have hi' : i < 4 := by omega
  have dx := hx.der.differentiableAt
  have dy := hy.der.differentiableAt
  have dz := hz.der.differentiableAt
  have ev : (v 0).a = 0 ∧ (v 0).b = 0 ∧ (v 0).c = 0 := by
    simp only [v,hx.val,hy.val]; interval_cases i <;> norm_num [params]; omega
  have dv : DifferentiableAt ℝ (fun t => (v t).a) 0 ∧
      DifferentiableAt ℝ (fun t => (v t).b) 0 ∧ DifferentiableAt ℝ (fun t => (v t).c) 0 := by
    unfold v; interval_cases i <;> norm_num [params] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  obtain ⟨u,hu⟩ := jet_exists (v := fun t => (v t).a) ev.1 dv.1
  obtain ⟨r,hr⟩ := jet_exists (v := fun t => (v t).b) ev.2.1 dv.2.1
  obtain ⟨s,hs⟩ := jet_exists (v := fun t => (v t).c) ev.2.2 dv.2.2
  have hu' : Jet (fun t => if i == 3 then -(v t).a else (v t).a) 0
      (if pos then u else -u) := by
    apply (hu.sign (i == 3)).cast
    · simp
    by_cases h₃ : i = 3
    · simp [h₃,hp h₃]
    have h₂ : i < 2 := by omega
    cases pos
    · have h₀ : Jet (fun t => (v t).a) 0 0 := by
        have he := (Jet.const (1/2)).mul ((hx.mul hy).mul hz)
        have hh := hc rfl h₂
        unfold v; interval_cases i <;> norm_num [params,hh] at he ⊢ <;> exact he
      simp [h₃,hu.der.unique h₀.der]
    · simp [h₃]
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
  exact orthogonal_jet p (V := fun t => (v t).toCh) hi' hu hr hs ht₀ ht₁ ht₂

theorem repeated_corner (p : Endpt) {i : ℕ} {pos : Bool} {v : ℝ → Params} {a k q : ℝ}
    (hi : i < 6) (hi' : i ≠ 3) (hv : Regular v)
    (ha : Jet (fun t => (v t).a) 0 a) (hb : Jet (fun t => (v t).b) 0 a)
    (hc : Jet (fun t => (v t).c) 1 (-2*k*q))
    (hp : (v 0).P = 1) (hq : (v 0).Q = q) (hh : (v 0).H = q) (hq' : 0 < q)
    (hf : Jet (fun t => (v t).f) 0 k) (hg : (v 0).g = 1) (hr : (v 0).scale = 1) :
    Jet (fun t => gap p i pos (v t).toCh) 0 0 := by
  have e : sinc h = h⁻¹ := by
    rw [sinc_of_ne_zero hpos.ne',show sin h = 1 from sin_pi_div_two,one_div]
  have h₀ : (v 0).f = 0 := hf.val
  obtain ⟨⟨s,hs⟩,⟨r,hr'⟩,ht⟩ := repeated_angles hv.smooth
    (by simp [Params.toCh,hp,hr,e]) (by simp [Params.toCh,Params.s,hp,h₀,hr,e])
    (by simp [Params.toCh,hq,h₀]) (by simp [Params.toCh,hh,h₀]) hq' hf hg
  exact repeated_jet p (V := fun t => (v t).toCh) hi hi' ha hb hc hs hr' ht

theorem repeated_corner01 (p : Endpt) {i : ℕ} {pos : Bool} {x y z : ℝ → ℝ} {a b c r : ℝ}
    (hi : i < 2) (hx : Jet x 0 a) (hy : Jet y r b) (hz : Jet z 1 c) (hr : r ≤ 1) :
    Jet (fun t => gap p i pos (chart i (x t) (y t) (z t))) 0 0 := by
  have hv := regular i (by omega) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have ha := (Jet.const (1/2)).mul ((hx.mul hy).mul hz)
  have hb := ha.add ((Jet.const (1/2)).mul ((hx.mul hy).mul ((Jet.const 1).sub hz)))
  have hc := hb.add ((Jet.const 1).sub hx)
  apply repeated_corner p (a := a*r/2) (k := a) (q := 1/2-1/4*r)
    (by omega) (by omega) hv
  all_goals interval_cases i <;> norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | linarith | apply ha.cast <;> ring |
    apply hb.cast <;> ring | apply hc.cast <;> ring

theorem repeated_corner4 (p : Endpt) {pos : Bool} {x y z : ℝ → ℝ} {a b c r : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 1 b) (hz : Jet z r c) :
    Jet (fun t => gap p 4 pos (chart 4 (x t) (y t) (z t))) 0 0 := by
  have hv := regular 4 (by decide) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have he := hx.mul ((Jet.const 1).sub hy.sq)
  have hu := he.mul hz
  have hm := he.mul ((Jet.const 1).sub hz)
  have ha := ((Jet.const (1/3)).mul hu).add ((Jet.const (1/2)).mul (hx.mul hy.sq))
  have hb := (ha.add ((Jet.const (1/3)).mul hu)).add ((Jet.const (1/2)).mul hm)
  have hc := hb.add ((Jet.const 1).sub hx)
  apply repeated_corner p (a := a/2) (k := a) (q := 1/4) (by decide) (by decide) hv
  all_goals norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | apply ha.cast <;> ring | apply hb.cast <;> ring |
    apply hc.cast <;> ring

theorem repeated_corner5 (p : Endpt) {pos : Bool} {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Jet x 0 a) (hy : Jet y 1 b) (hz : Jet z 0 c) :
    Jet (fun t => gap p 5 pos (chart 5 (x t) (y t) (z t))) 0 0 := by
  have hv := regular 5 (by decide) hx.der.differentiableAt hy.der.differentiableAt
    hz.der.differentiableAt
  have hu := hx.mul ((Jet.const 1).sub hy.sq)
  have hl := ((Jet.const 1).sub hx).mul ((Jet.const 1).sub hz)
  have hv' := ((Jet.const 1).sub hx).mul hz
  have ha := ((Jet.const (1/3)).mul hu).add
    ((Jet.const (1/2)).mul ((hx.mul hy.sq).add hv'))
  have hb := ha.add ((Jet.const (1/3)).mul hu)
  have hc := (hb.add hl).add ((Jet.const (1/2)).mul hv')
  apply repeated_corner p (a := (a+c)/2) (k := a) (q := 1/4) (by decide) (by decide) hv
  all_goals norm_num [params,hx.val,hy.val,hz.val]
  all_goals first | exact hx | apply ha.cast <;> ring | apply hb.cast <;> ring |
    apply hc.cast <;> ring

end FejesToth.AllMeasures.Verify
