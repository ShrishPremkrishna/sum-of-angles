import AngleSum.Checker.ChartInterpret

/-! Exact identities on the faces where the checker removes a factor.
These hold for the fixed analytic branches, independently of which branch
agrees with the absolute value on the interior. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem D_zero : D 0 = 0 := by simp [D,Q]
theorem J_zero : J 0 = 0 := by simp [J,Q,D_zero]

theorem pivot_parallel {b t : ℝ} {fp fo ft : Bool} (hb : fp = true ∨ b = 0) :
    pivot b 1 t fp fo ft = u b := by
  have ep : (if fp then -(1-b-1) else 1-b-1) = b := by
    rcases hb with e|e
    · simp only [e,↓reduceIte]; ring
    · simp [e]
  dsimp only [pivot]
  rw [ep,sub_self,zero_add,sub_self,mul_zero]
  simp only [neg_zero,ite_self,mul_zero,zero_mul,add_zero,u,l,w,D_one,J_one,lam,f]
  ring

theorem pivot_plus (b c : ℝ) (fp : Bool) :
    pivot b c 1 fp false false = 1/2 + w (1-c+b) - 3/10*(D b+D c) := by
  simp only [pivot,mul_one,h,sin_pi_div_two,one_pow,Bool.false_eq_true,↓reduceIte]
  ring

theorem pivot_minus (b c : ℝ) (fp : Bool) :
    pivot b c (-1) fp false true =
      1/2 + w (if fp then -(1-b-c) else 1-b-c) - 3/10*(D b+D c) := by
  simp only [pivot,mul_neg_one,h,sin_neg,sin_pi_div_two,neg_sq,one_pow,neg_neg,
    Bool.false_eq_true,↓reduceIte]
  ring

theorem pivot_flip (b c : ℝ) (fp : Bool) :
    pivot b c 1 fp true false =
      1/2 + w (if fp then -(1-b-c) else 1-b-c) - 3/10*(D b+D c) := by
  simp only [pivot,mul_one,h,sin_pi_div_two,one_pow,Bool.false_eq_true,↓reduceIte]
  ring

theorem slope_zero (a b : ℝ) : slope 0 a b = 1 := by simp [slope]

theorem parallel_face {i : ℕ} {pos : Bool} {v : Ch} (hc : v.c = 1) (ha : v.a = v.b)
    (he : i ≥ 5 ∨ v.b = 0) (ht : v.t₂ = 1) (hi : i ≠ 3) :
    slack i pos v = 0 := by
  have hp : decide (i ≥ 5) = true ∨ v.b = 0 := by simpa using he
  have hp' : decide (i ≥ 4) = true ∨ v.b = 0 := by
    rcases he with h|h
    · left; exact decide_eq_true (by omega)
    · exact Or.inr h
  rw [slack,hc,ha,ht,show (i == 3) = false by simp [hi],
    pivot_parallel hp',pivot_parallel hp,pivot_plus,sub_add_cancel,J_one]
  simp only [u,w,J_one,D_one]
  unfold f
  ring

theorem x_zero (i : ℕ) (hi : i < 7) (pos : Bool) (y z : ℝ) :
    slack i pos (chart i 0 y z) = 0 := by
  by_cases h₆ : i = 6
  · subst i
    let v := chart 6 0 y z
    have ea : v.a = 1 := by norm_num [v,chart,Params.toCh,params]
    have eb : v.b = 1 := by norm_num [v,chart,Params.toCh,params]
    have ec : v.c = 1 := by norm_num [v,chart,Params.toCh,params]
    change slack 6 pos v = 0
    rw [slack,ea,eb,ec,pivot_parallel (Or.inl (by decide)),
      pivot_parallel (Or.inl (by decide)),pivot_parallel (Or.inl (by decide))]
    norm_num [u,J_one,D_one]
  by_cases h₃ : i = 3
  · subst i
    let v := chart 3 0 y z
    have ea : v.a = 0 := by norm_num [v,chart,Params.toCh,params]
    have eb : v.b = 0 := by norm_num [v,chart,Params.toCh,params]
    have ec : v.c = 1 := by norm_num [v,chart,Params.toCh,params]
    have et : v.t₂ = 1 := by norm_num [v,Ch.t₂,chart,Params.toCh,params,slope_zero]
    change slack 3 pos v = 0
    rw [slack,ea,eb,ec,et,pivot_parallel (Or.inr rfl),
      pivot_parallel (Or.inr rfl),show (3 == (3:ℕ)) = true by decide,pivot_flip]
    norm_num [w,u,J_one,D_one,J_zero,D_zero]
  apply parallel_face _ _ _ _ h₃
  all_goals interval_cases i <;> norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero] at *
  ring

theorem z_zero (pos : Bool) (x y : ℝ) : slack 6 pos (chart 6 x y 0) = 0 := by
  apply parallel_face _ _ (Or.inl (by decide)) _ (by decide)
  all_goals norm_num [chart,Params.toCh,params,Ch.t₂,slope_zero]
  ring

theorem planar_face {i : ℕ} {v : Ch} (hg : v.g = 0)
    (e : (if i ≥ 4 then -(1-v.b-v.c) else 1-v.b-v.c) = v.a)
    (e' : if i = 3 then v.a+v.b+v.c = 1 else v.b+v.c = 1+v.a) :
    slack i false v = 0 := by
  have et₀ : v.t₀ = -1 := by rw [Ch.t₀,hg,slope_zero]
  have et₁ : v.t₁ = 1 := by rw [Ch.t₁,hg,slope_zero]
  have et₂ : v.t₂ = 1 := by rw [Ch.t₂,hg,mul_zero,slope_zero]
  rw [slack,et₀,et₁,et₂,show (!false) = true by decide,pivot_minus]
  simp only [decide_eq_true_eq,e]
  by_cases hi : i = 3
  · simp only [hi,↓reduceIte] at e'
    subst i
    norm_num [pivot_flip]
    rw [show 1-v.a-v.c = v.b by linarith, show 1-v.a-v.b = v.c by linarith]
    unfold w f
    ring
  · simp only [hi,↓reduceIte] at e'
    rw [show (i == 3) = false by simp [hi],pivot_plus,pivot_plus,
      show 1-v.c+v.a = v.b by linarith,show 1-v.b+v.a = v.c by linarith]
    unfold w f
    ring

theorem y_zero (i : ℕ) (hi : 2 ≤ i) (hi' : i < 7) (x z : ℝ) :
    slack i false (chart i x 0 z) = 0 := by
  apply planar_face
  all_goals interval_cases i <;> norm_num [chart,Params.toCh,params]
  all_goals ring

theorem pivot_transverse (c : ℝ) (fp fo ft : Bool) : pivot 0 c 0 fp fo ft = 0 := by
  simp [pivot,u,J_zero,D_zero]

theorem pivot_perp (c : ℝ) (fo : Bool) : pivot 0 0 c false fo false = J c := by
  simp [pivot,u,l,w,J_zero,D_zero,J_one,D_one]
  unfold J D Q lam
  ring

theorem perpendicular_face {i : ℕ} {pos : Bool} {v : Params} (hi : i < 4)
    (ha : v.a = 0) (hb : v.b = 0) (hc : 0 ≤ v.c) (hc' : v.c < 1)
    (he : Sides v h h (h*(1-v.c))) (hf : 0 < v.f) (hg : 0 ≤ v.g) (hr : 0 < v.scale) :
    slack i pos v.toCh = 0 := by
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
  rw [slack,show v.toCh.a = 0 from ha,show v.toCh.b = 0 from hb,
    show v.toCh.c = v.c from rfl,e₀,e₁,e₂,pivot_transverse,pivot_transverse,
    show decide (i ≥ 6) = false by simp; omega,pivot_perp,J_zero]
  ring

theorem perp {i : ℕ} {x y z : ℝ} (pos : Bool) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : (i < 2 ∧ y = 0) ∨ (i = 3 ∧ y = 1)) :
    slack i pos (chart i x y z) = 0 := by
  have hi : i < 4 := by rcases hy with h|h <;> omega
  rcases hx.1.eq_or_lt with hx₀|hx₀
  · rw [← hx₀]; exact x_zero i (by omega) pos y z
  have ea : (params i x y z).a = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have eb : (params i x y z).b = 0 := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have ec : (params i x y z).c = 1-x := by
    rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params]
  have es := sides (show i < 7 by omega) x y z
  dsimp only at es
  simp only [ea,eb,neg_zero,ite_self,sub_zero,mul_one] at es
  apply perpendicular_face hi ea eb (by rw [ec]; linarith [hx.2]) (by rw [ec]; linarith) es
  all_goals rcases hy with ⟨he,rfl⟩|⟨hi₃,rfl⟩ <;> (first | subst i | interval_cases i) <;> norm_num [params,hx₀]

end FejesToth.Charts
