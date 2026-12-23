import AngleSum.AllMeasures.Branch
import AngleSum.Checker.ChartFaces

/-! Exact face cancellations for an arbitrary endpoint. -/
noncomputable section
namespace FejesToth.AllMeasures.Verify
open Real FejesToth.Charts
variable {r : Endpt}

theorem branch_parallel {b t : ℝ} {fp fo ft : Bool} (hb : fp = true ∨ b = 0) :
    analytic r b 1 t fp fo ft = b+r.f/2*D b := by
  have ep : (if fp then -(1-b-1) else 1-b-1) = b := by
    rcases hb with e|e
    · simp only [e,↓reduceIte]; ring
    · simp [e]
  dsimp only [analytic]
  rw [ep,sub_self,zero_add,sub_self,mul_zero]
  simp only [neg_zero,ite_self,mul_zero,zero_mul,add_zero,ell,base,weight,D_one]
  ring

theorem branch_plus (b c : ℝ) (fp : Bool) :
    analytic r b c 1 fp false false = 1/2 + weight r.f (1-c+b) - r.f/2*(D b+D c) := by
  simp only [analytic,mul_one,h,sin_pi_div_two,one_pow,Bool.false_eq_true,↓reduceIte]
  ring

theorem branch_minus (b c : ℝ) (fp : Bool) :
    analytic r b c (-1) fp false true =
      1/2 + weight r.f (if fp then -(1-b-c) else 1-b-c) - r.f/2*(D b+D c) := by
  simp only [analytic,mul_neg_one,h,sin_neg,sin_pi_div_two,neg_sq,one_pow,neg_neg,
    Bool.false_eq_true,↓reduceIte]
  ring

theorem branch_flip (b c : ℝ) (fp : Bool) :
    analytic r b c 1 fp true false =
      1/2 + weight r.f (if fp then -(1-b-c) else 1-b-c) - r.f/2*(D b+D c) := by
  simp only [analytic,mul_one,h,sin_pi_div_two,one_pow,Bool.false_eq_true,↓reduceIte]
  ring



theorem parallel_zero {i : ℕ} {pos : Bool} {v : Ch} (hc : v.c = 1) (ha : v.a = v.b)
    (he : i ≥ 5 ∨ v.b = 0) (ht : v.t₂ = 1) (hi : i ≠ 3) :
    gap r i pos v = 0 := by
  have hp : decide (i ≥ 5) = true ∨ v.b = 0 := by simpa using he
  have hp' : decide (i ≥ 4) = true ∨ v.b = 0 := by
    rcases he with h|h
    · left; exact decide_eq_true (by omega)
    · exact Or.inr h
  rw [gap,hc,ha,ht,show (i == 3) = false by simp [hi],
    branch_parallel hp',branch_parallel hp,branch_plus,sub_add_cancel]
  simp only [weight,D_one]
  ring

theorem x_face (i : ℕ) (hi : i < 7) (pos : Bool) (y z : ℝ) :
    gap r i pos (chart i 0 y z) = 0 := by
  by_cases h₆ : i = 6
  · subst i
    let v := chart 6 0 y z
    have ea : v.a = 1 := by norm_num [v,chart,Params.toCh,params]
    have eb : v.b = 1 := by norm_num [v,chart,Params.toCh,params]
    have ec : v.c = 1 := by norm_num [v,chart,Params.toCh,params]
    change gap r 6 pos v = 0
    rw [gap,ea,eb,ec,branch_parallel (Or.inl (by decide)),
      branch_parallel (Or.inl (by decide)),branch_parallel (Or.inl (by decide))]
    norm_num [D_one]
  by_cases h₃ : i = 3
  · subst i
    let v := chart 3 0 y z
    have ea : v.a = 0 := by norm_num [v,chart,Params.toCh,params]
    have eb : v.b = 0 := by norm_num [v,chart,Params.toCh,params]
    have ec : v.c = 1 := by norm_num [v,chart,Params.toCh,params]
    have et : v.t₂ = 1 := by norm_num [v,Ch.t₂,chart,Params.toCh,params,slope_zero]
    change gap r 3 pos v = 0
    rw [gap,ea,eb,ec,et,branch_parallel (Or.inr rfl),
      branch_parallel (Or.inr rfl),show (3 == (3:ℕ)) = true by decide,branch_flip]
    norm_num [weight,D_one,D_zero]
  apply parallel_zero _ _ _ _ h₃
  all_goals interval_cases i <;> norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero] at *
  ring

theorem z_face (pos : Bool) (x y : ℝ) : gap r 6 pos (chart 6 x y 0) = 0 := by
  apply parallel_zero _ _ (Or.inl (by decide)) _ (by decide)
  all_goals norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero]
  ring

theorem planar_zero {i : ℕ} {v : Ch} (hg : v.g = 0)
    (e : (if i ≥ 4 then -(1-v.b-v.c) else 1-v.b-v.c) = v.a)
    (e' : if i = 3 then v.a+v.b+v.c = 1 else v.b+v.c = 1+v.a) :
    gap r i false v = 0 := by
  have et₀ : v.t₀ = -1 := by rw [Ch.t₀,hg,slope_zero]
  have et₁ : v.t₁ = 1 := by rw [Ch.t₁,hg,slope_zero]
  have et₂ : v.t₂ = 1 := by rw [Ch.t₂,hg,mul_zero,slope_zero]
  rw [gap,et₀,et₁,et₂,show (!false) = true by decide,branch_minus]
  simp only [decide_eq_true_eq,e]
  by_cases hi : i = 3
  · simp only [hi,↓reduceIte] at e'
    subst i
    norm_num [branch_flip]
    rw [show 1-v.a-v.c = v.b by linarith, show 1-v.a-v.b = v.c by linarith]
    unfold weight
    ring
  · simp only [hi,↓reduceIte] at e'
    rw [show (i == 3) = false by simp [hi],branch_plus,branch_plus,
      show 1-v.c+v.a = v.b by linarith,show 1-v.b+v.a = v.c by linarith]
    unfold weight
    ring

theorem y_face (i : ℕ) (hi : 2 ≤ i) (hi' : i < 7) (x z : ℝ) :
    gap r i false (chart i x 0 z) = 0 := by
  apply planar_zero
  all_goals interval_cases i <;> norm_num [chart,Params.toCh,params]
  all_goals ring

theorem branch_transverse (c : ℝ) (fp fo ft : Bool) : analytic r 0 c 0 fp fo ft = r.g/2*D c := by
  simp [analytic,base,D_zero]
  left
  ring

theorem branch_perp (c : ℝ) (fo : Bool) : analytic r 0 0 c false fo false = c-r.g*D c := by
  simp [analytic,base,ell,weight,D_zero,D_one]
  unfold D Q
  ring

theorem perp_zero {i : ℕ} {pos : Bool} {v : Params} (hi : i < 4)
    (ha : v.a = 0) (hb : v.b = 0) (hc : 0 ≤ v.c) (hc' : v.c < 1)
    (he : Sides v h h (h*(1-v.c))) (hf : 0 < v.f) (hg : 0 ≤ v.g) (hr : 0 < v.scale) :
    gap r i pos v.toCh = 0 := by
  have hl : 0 < h*(1-v.c) := mul_pos hpos (sub_pos.mpr hc')
  have hu : h*(1-v.c) ≤ h := mul_le_of_le_one_right hpos.le (by linarith)
  have hp : h+h+h*(1-v.c) < 2*π := by unfold h at *; linarith [pi_pos]
  obtain ⟨e₀,e₁,e₂,_⟩ := angles he hl hu le_rfl (by linarith) hp hf hg hr
  have e : sim h h (h*(1-v.c)) = 0 := by simp [sim,h,cos_pi_div_two]
  have e' : sim (h*(1-v.c)) h h = v.c := by
    have hb' : h*v.c ≤ h := mul_le_of_le_one_right hpos.le hc'.le
    have h₀ : -(π/2) ≤ h*v.c := by
      exact le_trans (by linarith [pi_pos]) (mul_nonneg hpos.le hc)
    rw [sim,mul_sub,mul_one,show cos h = 0 from cos_pi_div_two,
      show sin h = 1 from sin_pi_div_two,zero_mul,sub_zero,mul_one,div_one,
      show cos (h-h*v.c) = sin (h*v.c) from cos_pi_div_two_sub _, arcsin_sin h₀ hb',
      mul_div_cancel_left₀ _ hpos.ne']
  rw [e] at e₀ e₁
  rw [e'] at e₂
  rw [gap,show v.toCh.a = 0 from ha,show v.toCh.b = 0 from hb,
    show v.toCh.c = v.c from rfl,e₀,e₁,e₂,branch_transverse,branch_transverse,
    show decide (i ≥ 6) = false by simp; omega,branch_perp]
  ring

theorem perpendicular {i : ℕ} {x y z : ℝ} (pos : Bool) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : (i < 2 ∧ y = 0) ∨ (i = 3 ∧ y = 1)) :
    gap r i pos (chart i x y z) = 0 := by
  have hi : i < 4 := by rcases hy with h|h <;> omega
  rcases hx.1.eq_or_lt with hx₀|hx₀
  · rw [← hx₀]; exact x_face i (by omega) pos y z
  have ea : (params i x y z).a = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have eb : (params i x y z).b = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have ec : (params i x y z).c = 1-x := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have es := sides (show i < 7 by omega) x y z
  dsimp only at es
  simp only [ea,eb,neg_zero,ite_self,sub_zero,mul_one] at es
  apply perp_zero hi ea eb (by rw [ec]; linarith [hx.2]) (by rw [ec]; linarith) es
  all_goals rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params,hx₀]

end FejesToth.AllMeasures.Verify
