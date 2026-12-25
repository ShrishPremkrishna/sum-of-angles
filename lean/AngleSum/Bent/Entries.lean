import AngleSum.Bent.Smooth
import AngleSum.Bent.Mixed

/-! The entries of the two Gram matrices as integrals over the distance x from 1/2. -/
noncomputable section
namespace FejesToth.Bent
open Real intervalIntegral Set

def v' (x : ℝ) := -(927/500000)*x*(w x)⁻¹^2
def u (x : ℝ) := -2*x*v x
def u' (x : ℝ) := -2*v x - 2*x*v' x

/-! Symmetric functions `q, s, V` and antisymmetric functions `D, G, U` in x. -/
def symFn : Fin 3 → ℝ → ℝ := ![fun x => 1/4-x^2, fun x => cos (π*x), v]
def symFn' : Fin 3 → ℝ → ℝ := ![fun x => -2*x, fun x => -π*sin (π*x), v']
def antFn : Fin 4 → ℝ → ℝ := ![fun x => x, fun x => x-sin (π*x)/2, fun x => sin (3*π*x)+sin (π*x), u]
def antFn' : Fin 4 → ℝ → ℝ :=
  ![fun _ => 1, fun x => 1-π/2*cos (π*x), fun x => 3*π*cos (3*π*x)+π*cos (π*x), u']

theorem w_deriv (x : ℝ) : HasDerivAt w (-2*x) x := by
  unfold w
  exact ((hasDerivAt_pow 2 x).const_sub (2809/10000)).congr_deriv (by norm_num)

theorem inv_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : HasDerivAt (fun x => (w x)⁻¹) (2*x*(w x)⁻¹^2) x := by
  have hw : w x ≠ 0 := (lt_of_lt_of_le (by norm_num) (w_pos hx)).ne'
  refine ((w_deriv x).inv hw).congr_deriv ?_
  field_simp

theorem v_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : HasDerivAt v (v' x) x := by
  have h := ((inv_deriv hx).const_mul (309/10000)).const_sub 1 |>.const_mul (3/100)
  exact h.congr_deriv (by unfold v'; ring)

theorem dlin (c x : ℝ) : HasDerivAt (fun x => c*x) c x := by
  simpa using (hasDerivAt_id' x).const_mul c
theorem dsin (c x : ℝ) : HasDerivAt (fun x => sin (c*x)) (c*cos (c*x)) x :=
  (dlin c x).sin.congr_deriv (mul_comm _ _)
theorem dcos (c x : ℝ) : HasDerivAt (fun x => cos (c*x)) (-(c*sin (c*x))) x :=
  (dlin c x).cos.congr_deriv (by ring)

theorem u_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : HasDerivAt u (u' x) x :=
  ((dlin (-2) x).mul (v_deriv hx)).congr_deriv (by unfold u'; ring)

theorem v'_cont : ContinuousOn v' (Icc (0:ℝ) (1/2)) := by
  have h : ContinuousOn (fun x : ℝ => -(927/500000)*x) (Icc (0:ℝ) (1/2)) := by fun_prop
  exact h.mul (w_cont.pow 2)
theorem u'_cont : ContinuousOn u' (Icc (0:ℝ) (1/2)) := by
  have h1 : ContinuousOn (fun x => -2*v x) (Icc (0:ℝ) (1/2)) := continuousOn_const.mul v_cont
  have h2 : ContinuousOn (fun x : ℝ => 2*x) (Icc (0:ℝ) (1/2)) := by fun_prop
  exact h1.sub (h2.mul v'_cont)

theorem v_half : v (1/2) = 0 := by norm_num [v, w]
theorem u_half : u (1/2) = 0 := by rw [u, v_half, mul_zero]

theorem symFn_deriv (k : Fin 3) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (symFn k) (symFn' k x) x := by
  fin_cases k
  · exact ((hasDerivAt_pow 2 x).const_sub (1/4)).congr_deriv (by simp [symFn'])
  · exact (dcos π x).congr_deriv (by simp [symFn'])
  · exact v_deriv hx
theorem antFn_deriv (k : Fin 4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (antFn k) (antFn' k x) x := by
  fin_cases k
  · exact hasDerivAt_id' x
  · exact ((hasDerivAt_id' x).sub ((dsin π x).div_const 2)).congr_deriv (by simp [antFn']; ring)
  · exact (dsin (3*π) x).add (dsin π x)
  · exact u_deriv hx
theorem symFn'_cont (k : Fin 3) : ContinuousOn (symFn' k) (Icc (0:ℝ) (1/2)) := by
  fin_cases k
  · change ContinuousOn (fun x : ℝ => -2*x) _; fun_prop
  · change ContinuousOn (fun x : ℝ => -π*sin (π*x)) _; fun_prop
  · exact v'_cont
theorem antFn'_cont (k : Fin 4) : ContinuousOn (antFn' k) (Icc (0:ℝ) (1/2)) := by
  fin_cases k
  · exact continuousOn_const
  · change ContinuousOn (fun x : ℝ => 1-π/2*cos (π*x)) _; fun_prop
  · change ContinuousOn (fun x : ℝ => 3*π*cos (3*π*x)+π*cos (π*x)) _; fun_prop
  · exact u'_cont

/-! Powers of 1/w. -/

def W (m : ℕ) := ∫ x in (0:ℝ)..1/2, (w x)⁻¹^m

theorem W_one : W 1 = L/(53/50) := by
  have h := moment 0
  simpa [W, mom] using h

theorem W_succ (m : ℕ) : 2*(m+1)*(2809/10000)*W (m+2) = 1/2*(10000/309)^(m+1)+(2*(m+1)-1)*W (m+1) := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) (1/2)) : HasDerivAt (fun x => x*(w x)⁻¹^(m+1))
      (2*(m+1)*(2809/10000)*(w x)⁻¹^(m+2)-(2*(m+1)-1)*(w x)⁻¹^(m+1)) x := by
    have hx' := uIcc_half ▸ hx
    have hw : w x ≠ 0 := (lt_of_lt_of_le (by norm_num) (w_pos hx')).ne'
    refine ((hasDerivAt_id' x).mul ((inv_deriv hx').pow (m+1))).congr_deriv ?_
    have e : x^2 = 2809/10000-w x := by unfold w; ring
    have e' : (w x)⁻¹*w x = 1 := inv_mul_cancel₀ hw
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    generalize (w x)⁻¹ = y at *
    linear_combination (2*(m+1)*y^(m+2))*e - 2*(m+1)*y^(m+1)*e'
  have c (k : ℕ) : ContinuousOn (fun x => (w x)⁻¹^k) (Icc (0:ℝ) (1/2)) := w_cont.pow k
  have c1 (a : ℝ) (k : ℕ) : ContinuousOn (fun x => a*(w x)⁻¹^k) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (c k)
  have h := integral_eq_sub_of_hasDerivAt hd (integrable ((c1 _ _).sub (c1 _ _)))
  rw [integral_sub (integrable (c1 _ _)) (integrable (c1 _ _)), integral_const_mul,
    integral_const_mul] at h
  change _*W (m+2)-_*W (m+1) = _ at h
  rw [show w (1/2) = 309/10000 by norm_num [w], zero_mul, sub_zero, inv_div] at h
  linarith

/-! The entries. -/

def sym (k l : Fin 3) := ∫ x in (0:ℝ)..1/2, symFn' k x*symFn' l x
def ant (k l : Fin 4) := ∫ x in (0:ℝ)..1/2, antFn' k x*antFn' l x

theorem sym_comm (k l : Fin 3) : sym k l = sym l k := by simp only [sym, mul_comm]
theorem ant_comm (k l : Fin 4) : ant k l = ant l k := by simp only [ant, mul_comm]

theorem sym02 : sym 0 2 = 2*vom 0 := by
  change ∫ x in (0:ℝ)..1/2, -2*x*v' x = _
  rw [parts (fun x _ => dlin (-2) x) (fun x hx => v_deriv hx) continuousOn_const v'_cont (by simp)
    (by rw [v_half, mul_zero]), integral_const_mul, ← v_moment]
  simp

theorem sym12 : sym 1 2 = π^2*I1 := by
  change ∫ x in (0:ℝ)..1/2, -π*sin (π*x)*v' x = _
  rw [parts (fun x _ => (dsin π x).const_mul (-π)) (fun x hx => v_deriv hx) (by fun_prop) v'_cont
    (by simp) (by rw [v_half, mul_zero]), I1, ← integral_const_mul, ← integral_neg]
  exact integral_congr fun x _ => by ring

theorem ant03 : ant 0 3 = 0 := by
  change ∫ x in (0:ℝ)..1/2, 1*u' x = _
  rw [parts (f := fun _ => 1) (f' := fun _ => 0) (fun x _ => hasDerivAt_const x 1)
    (fun x hx => u_deriv hx) continuousOn_const u'_cont (by simp [u]) (by rw [u_half, mul_zero])]
  simp

theorem ant13 : ant 1 3 = π^2*I2 := by
  change ∫ x in (0:ℝ)..1/2, (1-π/2*cos (π*x))*u' x = _
  rw [parts (fun x _ => ((dcos π x).const_mul (π/2)).const_sub 1) (fun x hx => u_deriv hx)
    (by fun_prop) u'_cont (by simp [u]) (by rw [u_half, mul_zero]), I2, ← integral_const_mul,
    ← integral_neg]
  exact integral_congr fun x _ => by simp only [u]; ring

theorem ant23 : ant 2 3 = -18*π^2*I3-2*π^2*I2 := by
  change ∫ x in (0:ℝ)..1/2, (3*π*cos (3*π*x)+π*cos (π*x))*u' x = _
  have s1 : ContinuousOn (fun x : ℝ => x*sin (3*π*x)) (Icc (0:ℝ) (1/2)) := by fun_prop
  have s2 : ContinuousOn (fun x : ℝ => x*sin (π*x)) (Icc (0:ℝ) (1/2)) := by fun_prop
  have c1 : ContinuousOn (fun x => -18*π^2*(x*sin (3*π*x)*v x)) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (s1.mul v_cont)
  have c2 : ContinuousOn (fun x => 2*π^2*(x*sin (π*x)*v x)) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (s2.mul v_cont)
  rw [parts (f := fun x => 3*π*cos (3*π*x)+π*cos (π*x))
    (f' := fun x => 3*π*(-(3*π*sin (3*π*x)))+π*(-(π*sin (π*x))))
    (fun x _ => ((dcos (3*π) x).const_mul (3*π)).add ((dcos π x).const_mul π))
    (fun x hx => u_deriv hx) (by fun_prop) u'_cont (by simp [u]) (by rw [u_half, mul_zero]), I2, I3,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub (integrable c1) (integrable c2),
    ← integral_neg]
  exact integral_congr fun x _ => by simp only [u]; ring

theorem sym22 : sym 2 2 = (927/500000)^2*(2809/10000*W 4-W 3) := by
  have c (a : ℝ) (k : ℕ) : ContinuousOn (fun x => a*(w x)⁻¹^k) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (w_cont.pow k)
  have e : sym 2 2 = ∫ x in (0:ℝ)..1/2, ((927/500000)^2*(2809/10000)*(w x)⁻¹^4-(927/500000)^2*(w x)⁻¹^3) := by
    refine integral_congr fun x hx => ?_
    have hw : w x ≠ 0 := (lt_of_lt_of_le (by norm_num) (w_pos (uIcc_half ▸ hx))).ne'
    have e : x^2 = 2809/10000-w x := by unfold w; ring
    have e' : (w x)⁻¹*w x = 1 := inv_mul_cancel₀ hw
    change v' x*v' x = _
    simp only [v']
    generalize (w x)⁻¹ = y at *
    linear_combination (927/500000)^2*y^4*e - (927/500000)^2*y^3*e'
  rw [e, integral_sub (integrable (c _ _)) (integrable (c _ _)), integral_const_mul, integral_const_mul]
  unfold W
  ring

theorem ant33 : ant 3 3 = (3/50)^2*(1/2+2*(309/10000)*W 1+((309/10000)^2-4*(309/10000)*(2809/10000))*W 2
    -4*(309/10000)^2*(2809/10000)*W 3+4*(309/10000)^2*(2809/10000)^2*W 4) := by
  have c (a : ℝ) (k : ℕ) : ContinuousOn (fun x => a*(w x)⁻¹^k) (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.mul (w_cont.pow k)
  let a : ℕ → ℝ := fun k => match k with
    | 0 => (3/50)^2
    | 1 => (3/50)^2*(2*(309/10000))
    | 2 => (3/50)^2*((309/10000)^2-4*(309/10000)*(2809/10000))
    | 3 => (3/50)^2*(-4*(309/10000)^2*(2809/10000))
    | _ => (3/50)^2*(4*(309/10000)^2*(2809/10000)^2)
  have e : ant 3 3 = ∫ x in (0:ℝ)..1/2, ∑ k ∈ Finset.range 5, a k*(w x)⁻¹^k := by
    refine integral_congr fun x hx => ?_
    have hw : w x ≠ 0 := (lt_of_lt_of_le (by norm_num) (w_pos (uIcc_half ▸ hx))).ne'
    have e : x^2 = 2809/10000-w x := by unfold w; ring
    have e' : (w x)⁻¹*w x = 1 := inv_mul_cancel₀ hw
    have hu : u' x = 3/50*(-1-309/10000*(w x)⁻¹+2*(309/10000)*(2809/10000)*(w x)⁻¹^2) := by
      simp only [u', v', v, div_eq_mul_inv _ (w x)]
      generalize (w x)⁻¹ = y at *
      linear_combination (927/250000)*y^2*e - (927/250000)*y*e'
    change u' x*u' x = _
    rw [hu]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    ring
  have h0 : W 0 = 1/2 := by simp [W]
  rw [e, integral_finsetSum fun k _ => integrable (c (a k) k)]
  simp only [integral_const_mul]
  change ∑ k ∈ Finset.range 5, a k*W k = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, a]
  ring

end FejesToth.Bent
