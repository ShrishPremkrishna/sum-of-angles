import AngleSum.Sharp.Gram
import AngleSum.Sharp.Kernel

/-! Two positive kernels: S0 and B0 stay positive after a quadratic form in q, s and in D, G is taken
away. The two rational matrices lie just below the inverse Gram matrices of these functions. -/
noncomputable section
namespace FejesToth.Sharp
open FejesToth.Angles Real
open AllMeasures (add scale outer)

/-- The kernel b+c-1 between lines, before the projection onto b-1/2 is removed. -/
def B1 (b c : ℝ) := (|1-b-c|-|b-c|)/2
def B0 (b c : ℝ) := B1 b c - 2*(b-1/2)*(c-1/2)

private theorem minima (x y : ℝ) :
    (|x+y| - |x-y|)/2 = orient x * orient y * min |x| |y| ∧
    (1 - |x-y| - |x+y|)/2 = min (1/2 - |x|) (1/2 - |y|) := by
  unfold orient
  simp only [abs_eq_max_neg]
  split_ifs <;> norm_num <;> constructor <;> grind

private theorem linear (c d t : ℝ) : HasDerivAt (fun t => c*t+d) c t := by
  simpa using ((hasDerivAt_id' t).const_mul c).add_const d

private theorem dsin (c t : ℝ) : HasDerivAt (fun t => sin (c*t)) (c*cos (c*t)) t := by
  simpa [mul_comm] using (hasDerivAt_mul_const (x := t) c).sin
private theorem dcos (c t : ℝ) : HasDerivAt (fun t => cos (c*t)) (-(c*sin (c*t))) t := by
  simpa [mul_comm] using (hasDerivAt_mul_const (x := t) c).cos

/-! The functions q and s. -/

def oddFn : Fin 2 → ℝ → ℝ := ![fun t => t-t^2, fun t => sin (π*t)]
def oddFn' : Fin 2 → ℝ → ℝ := ![fun t => 1-2*t, fun t => π*cos (π*t)]
def oddN (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  let u := (1-2*t)*sin (π*t) + 2/π*(1-cos (π*t))
  ![![t-2*t^2+4/3*t^3, u], ![u, π^2/2*t+π/4*sin (2*π*t)]]

private theorem odd_smooth : Dominates (Set.Icc 0 (1/2)) min oddFn (oddN (1/2)) := by
  refine smooth (κ := Fin 2) oddFn oddFn' (fun k l t => oddN t k l) ?_ ?_ ?_ ?_
  · intro k t
    fin_cases k
    · exact ((hasDerivAt_id' t).sub (hasDerivAt_pow 2 t)).congr_deriv (by simp [oddFn'])
    · exact dsin π t
  · have hu (t : ℝ) : HasDerivAt (fun t => (1-2*t)*sin (π*t) + 2/π*(1-cos (π*t)))
        ((1-2*t)*(π*cos (π*t))) t := by
      have h1 := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).mul (dsin π t)
      have h2 := ((hasDerivAt_const t (1:ℝ)).sub (dcos π t)).const_mul (2/π)
      refine (h1.add h2).congr_deriv ?_
      have := pi_ne_zero
      simp only [Pi.sub_apply]
      field_simp
      ring
    intro k l t
    fin_cases k <;> fin_cases l
    · have h := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add
        ((hasDerivAt_pow 3 t).const_mul (4/3))
      exact h.congr_deriv (by simp [oddFn']; ring)
    · exact hu t
    · exact (hu t).congr_deriv (by simp [oddFn']; ring)
    · have h := ((hasDerivAt_id' t).const_mul (π^2/2)).add ((dsin (2*π) t).const_mul (π/4))
      refine h.congr_deriv ?_
      simp only [oddFn', Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
      rw [mul_assoc 2 π t, cos_two_mul]
      ring
  · intro k; fin_cases k <;> simp [oddFn]
  · intro k l; fin_cases k <;> fin_cases l <;> simp [oddN]

theorem odd_dominates : Dominates (Set.Icc 0 1) S0 ![q, s] ![![1/6, 2/π], ![2/π, π^2/4]] := by
  intro ι _ b hb m a
  have h := odd_smooth (fun i => 1/2-|b i-1/2|) (fun i => ⟨sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩), sub_le_self _ (abs_nonneg _)⟩) m a
  have e1 (b c : ℝ) : min (1/2-|b-1/2|) (1/2-|c-1/2|) = S0 b c := by
    rw [← (minima _ _).2]
    unfold S0
    rw [show b-1/2-(c-1/2) = b-c by ring, show b-1/2+(c-1/2) = -(1-b-c) by ring, abs_neg]
  have e2 (b : ℝ) (k : Fin 2) : oddFn k (1/2-|b-1/2|) = (![q,s] : Fin 2 → ℝ → ℝ) k b := by
    fin_cases k
    · change 1/2-|b-1/2|-(1/2-|b-1/2|)^2 = b*(1-b)
      linear_combination -sq_abs (b-1/2)
    · change sin (π*(1/2-|b-1/2|)) = sin (π*b)
      rcases abs_cases (b-1/2) with ⟨h,_⟩|⟨h,_⟩
      · rw [h, ← sin_pi_sub]; congr 1; ring
      · rw [h]; congr 1; ring
  have e3 : oddN (1/2) = ![![1/6, 2/π], ![2/π, π^2/4]] := by
    have h1 : sin (π*(1/2)) = 1 := by rw [← div_eq_mul_one_div, sin_pi_div_two]
    have h2 : cos (π*(1/2)) = 0 := by rw [← div_eq_mul_one_div, cos_pi_div_two]
    have h3 : sin (2*π*(1/2)) = 0 := by rw [show 2*π*(1/2) = π by ring, sin_pi]
    unfold oddN
    rw [h1, h2, h3]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
    ring
  simpa only [e1, e2, e3] using h

/-! The functions D and G. -/

def evenFn : Fin 3 → ℝ → ℝ :=
  ![fun t => t, fun t => t-sin (π*t)/2, fun t => sin (3*π*t)+sin (π*t)]
def evenFn' : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun t => 1-π/2*cos (π*t), fun t => 3*π*cos (3*π*t)+π*cos (π*t)]
def evenN (t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let u := t-sin (π*t)/2
  let v := sin (3*π*t)+sin (π*t)
  let w := v-π^2/2*(3/2*(sin (4*π*t)/(4*π)+sin (2*π*t)/(2*π))+t/2+sin (2*π*t)/(4*π))
  ![![t, u, v], ![u, t-sin (π*t)+π^2/4*(t/2+sin (2*π*t)/(4*π)), w],
    ![v, w, π^2*(9*(t/2+sin (6*π*t)/(12*π))+3*(sin (4*π*t)/(4*π)+sin (2*π*t)/(2*π))+t/2+
      sin (2*π*t)/(4*π))]]

private theorem dsin' (c d t : ℝ) (hc : c ≠ 0) : HasDerivAt (fun t => sin (c*t)/(d*c)) (cos (c*t)/d) t := by
  refine ((dsin c t).div_const (d*c)).congr_deriv ?_
  by_cases hd : d = 0
  · simp [hd]
  · field_simp

private theorem even_smooth : Dominates (Set.Icc 0 (1/2)) min evenFn (evenN (1/2)) := by
  have hp := pi_ne_zero
  have e2 (t : ℝ) : cos (2*π*t) = 2*cos (π*t)^2-1 := by rw [mul_assoc 2 π t, cos_two_mul]
  have e3 (t : ℝ) : cos (3*π*t) = 4*cos (π*t)^3-3*cos (π*t) := by
    rw [mul_assoc 3 π t, cos_three_mul]
  have e4 (t : ℝ) : cos (4*π*t) = 2*(2*cos (π*t)^2-1)^2-1 := by
    rw [show 4*π*t = 2*(2*(π*t)) by ring, cos_two_mul, cos_two_mul]
  have e6 (t : ℝ) : cos (6*π*t) = 2*(4*cos (π*t)^3-3*cos (π*t))^2-1 := by
    rw [show 6*π*t = 2*(3*(π*t)) by ring, cos_two_mul, cos_three_mul]
  have d1 (t : ℝ) : HasDerivAt (fun t => t-sin (π*t)/2) (1-π/2*cos (π*t)) t :=
    ((hasDerivAt_id' t).sub ((dsin π t).div_const 2)).congr_deriv (by ring)
  have d2 (t : ℝ) : HasDerivAt (fun t => sin (3*π*t)+sin (π*t)) (3*π*cos (3*π*t)+π*cos (π*t)) t :=
    (dsin (3*π) t).add (dsin π t)
  have s2 (t : ℝ) : HasDerivAt (fun t => sin (2*π*t)/(2*π)) (cos (2*π*t)) t := by
    simpa using dsin' (2*π) 1 t (by positivity)
  have s2' (t : ℝ) : HasDerivAt (fun t => sin (2*π*t)/(4*π)) (cos (2*π*t)/2) t := by
    simpa [show 2*(2*π) = 4*π by ring] using dsin' (2*π) 2 t (by positivity)
  have s4 (t : ℝ) : HasDerivAt (fun t => sin (4*π*t)/(4*π)) (cos (4*π*t)) t := by
    simpa using dsin' (4*π) 1 t (by positivity)
  have s6 (t : ℝ) : HasDerivAt (fun t => sin (6*π*t)/(12*π)) (cos (6*π*t)/2) t := by
    simpa [show 2*(6*π) = 12*π by ring] using dsin' (6*π) 2 t (by positivity)
  have dw (t : ℝ) : HasDerivAt (fun t => sin (3*π*t)+sin (π*t)-π^2/2*(3/2*(sin (4*π*t)/(4*π)+
      sin (2*π*t)/(2*π))+t/2+sin (2*π*t)/(4*π)))
      ((1-π/2*cos (π*t))*(3*π*cos (3*π*t)+π*cos (π*t))) t := by
    refine ((d2 t).sub ((((((s4 t).add (s2 t)).const_mul (3/2)).add
      ((hasDerivAt_id' t).div_const 2)).add (s2' t)).const_mul (π^2/2))).congr_deriv ?_
    rw [e2, e3, e4]
    ring
  intro ι _ b hb m a
  refine smooth (κ := Fin 3) evenFn evenFn' (fun k l t => evenN t k l) ?_ ?_ ?_ ?_ b hb m a
  · intro k t
    fin_cases k
    · exact hasDerivAt_id' t
    · exact d1 t
    · exact d2 t
  · intro k l t
    fin_cases k <;> fin_cases l
    · exact (hasDerivAt_id' t).congr_deriv (one_mul 1).symm
    · exact (d1 t).congr_deriv (one_mul _).symm
    · exact (d2 t).congr_deriv (one_mul _).symm
    · exact (d1 t).congr_deriv (mul_one _).symm
    · refine (((hasDerivAt_id' t).sub (dsin π t)).add ((((hasDerivAt_id' t).div_const 2).add
        (s2' t)).const_mul (π^2/4))).congr_deriv ?_
      change _ = (1-π/2*cos (π*t))*(1-π/2*cos (π*t))
      rw [e2]
      ring
    · exact dw t
    · exact (d2 t).congr_deriv (mul_one _).symm
    · exact (dw t).congr_deriv (mul_comm _ _)
    · refine (((((((hasDerivAt_id' t).div_const 2).add (s6 t)).const_mul 9).add
        (((s4 t).add (s2 t)).const_mul 3)).add ((hasDerivAt_id' t).div_const 2)).add
        (s2' t)).const_mul (π^2) |>.congr_deriv ?_
      change _ = (3*π*cos (3*π*t)+π*cos (π*t))*(3*π*cos (3*π*t)+π*cos (π*t))
      rw [e2, e3, e4, e6]
      ring
  · intro k; fin_cases k <;> simp [evenFn]
  · intro k l; fin_cases k <;> fin_cases l <;> simp [evenN]

theorem even_dominates : Dominates (Set.Icc 0 1) B1 ![fun b => b-1/2, D, G]
    ![![1/2, 0, 0], ![0, π^2/16-1/2, -(π^2/8)], ![0, -(π^2/8), 5*π^2/2]] := by
  intro ι _ b hb m a
  have h := even_smooth (fun i => |b i-1/2|) (fun i => ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩) (fun i => m i*orient (b i-1/2)) a
  have e1 (b c : ℝ) : orient (b-1/2)*orient (c-1/2)*min |b-1/2| |c-1/2| = B1 b c := by
    rw [← (minima _ _).1]
    unfold B1
    rw [show b-1/2-(c-1/2) = b-c by ring, show b-1/2+(c-1/2) = -(1-b-c) by ring, abs_neg]
  have e2 (b : ℝ) (k : Fin 3) : orient (b-1/2)*evenFn k |b-1/2| =
      (![fun b => b-1/2, D, G] : Fin 3 → ℝ → ℝ) k b := by
    have hD : D b = b-1/2-sin (π*(b-1/2))/2 := by
      rw [D_cos, mul_sub, ← div_eq_mul_one_div, sin_sub_pi_div_two]; ring
    have hG : G b = sin (3*π*(b-1/2))+sin (π*(b-1/2)) := by
      unfold G
      rw [show 3*π*(b-1/2) = 3*(π*b)-π/2-π by ring, sin_sub_pi, sin_sub_pi_div_two,
        mul_sub, ← div_eq_mul_one_div, sin_sub_pi_div_two]
      ring
    fin_cases k
    · change orient (b-1/2)*|b-1/2| = b-1/2
      unfold orient
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
    · change orient (b-1/2)*(|b-1/2|-sin (π*|b-1/2|)/2) = D b
      rw [hD]
      unfold orient
      split_ifs with h
      · rw [abs_of_neg h, mul_neg, sin_neg]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
    · change orient (b-1/2)*(sin (3*π*|b-1/2|)+sin (π*|b-1/2|)) = G b
      rw [hG]
      unfold orient
      split_ifs with h
      · rw [abs_of_neg h, mul_neg, mul_neg, sin_neg, sin_neg]; ring
      · rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have e3 : evenN (1/2) =
      ![![1/2, 0, 0], ![0, π^2/16-1/2, -(π^2/8)], ![0, -(π^2/8), 5*π^2/2]] := by
    have h1 : sin (π*(1/2)) = 1 := by rw [← div_eq_mul_one_div, sin_pi_div_two]
    have h2 : sin (2*π*(1/2)) = 0 := by rw [show 2*π*(1/2) = π by ring, sin_pi]
    have h3 : sin (3*π*(1/2)) = -1 := by
      rw [show 3*π*(1/2) = π/2+π by ring, sin_add_pi, sin_pi_div_two]
    have h4 : sin (4*π*(1/2)) = 0 := by rw [show 4*π*(1/2) = 2*π by ring, sin_two_pi]
    have h6 : sin (6*π*(1/2)) = 0 := by
      rw [show 6*π*(1/2) = π+2*π by ring, sin_add_two_pi, sin_pi]
    unfold evenN
    rw [h1, h2, h3, h4, h6]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  have e4 : energy (fun i => m i*orient (b i-1/2)) (fun i j => min |b i-1/2| |b j-1/2|) =
      energy m (fun i j => B1 (b i) (b j)) := by
    unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← e1]
    ring
  rw [e3, e4] at h
  simpa only [mul_assoc, e2] using h

/-! The rational matrices. -/

def T0 : Fin 3 → ℝ := ![414774156897/10^9, -107016824025/10^9, 28016939014/10^9]
def T1 : Fin 3 → ℝ := ![1812735450682/10^11, 90636772534/10^11, 8584685968/10^11]

theorem quadratic {A B C : ℝ} (hA : 0 < A) (h : 0 ≤ A*C-B^2) (x y : ℝ) :
    0 ≤ A*x^2+2*B*(x*y)+C*y^2 := by
  have e : A*(A*x^2+2*B*(x*y)+C*y^2) = (A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
  exact nonneg_of_mul_nonneg_right (e ▸ by positivity) hA

theorem odd_base : On (fun b c => S0 b c - (T0 0*(q b*q c)+T0 1*(q b*s c+s b*q c)+T0 2*(s b*s c))) := by
  have hl := pi_gt_d20
  have hu := pi_lt_d20
  let M : Fin 2 → Fin 2 → ℝ := ![![-T0 0, -T0 1], ![-T0 1, -T0 2]]
  have cond (v : Fin 2 → ℝ) : ∃ a : Fin 2 → ℝ, 0 ≤ 1*(2*∑ k, a k*v (id k)-∑ k, ∑ l, a k*a l*
      (![![1/6, 2/π], ![2/π, π^2/4]] : Fin 2 → Fin 2 → ℝ) k l)+∑ k, ∑ l, v k*v l*M k l := by
    refine ⟨![T0 0*v 0+T0 1*v 1, T0 1*v 0+T0 2*v 1], ?_⟩
    set x := T0 0*v 0+T0 1*v 1 with hx
    set y := T0 1*v 0+T0 2*v 1 with hy
    let c : ℝ := 2/3.14159265358979323847
    let e : ℝ := 2/3.14159265358979323846-c
    have c1 : c ≤ 2/π := div_le_div_of_nonneg_left (by norm_num) pi_pos hu.le
    have c2 : 2/π ≤ c+e := by
      rw [show c+e = 2/3.14159265358979323846 by unfold e; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl.le
    have c3 : π^2 ≤ 3.14159265358979323847^2 := pow_le_pow_left₀ pi_pos.le hu.le 2
    have b1 : 2*(x*y)*(2/π) ≤ 2*(x*y)*c + e*(x^2+y^2) := by
      have p1 := mul_nonneg (sub_nonneg.mpr c1) (sq_nonneg (x-y))
      have p2 := mul_nonneg (sub_nonneg.mpr c2) (add_nonneg (sq_nonneg x) (sq_nonneg y))
      nlinarith
    have b2 := mul_le_mul_of_nonneg_right c3 (sq_nonneg y)
    have key : 0 ≤ (x*v 0+y*v 1)-(x^2/6+2*(x*y)*c+e*(x^2+y^2)+3.14159265358979323847^2*y^2/4) := by
      have := quadratic (A := T0 0-(T0 0^2/6+2*(T0 0*T0 1)*c+e*(T0 0^2+T0 1^2)+
          3.14159265358979323847^2*T0 1^2/4))
        (B := T0 1-(T0 0*T0 1/6+(T0 0*T0 2+T0 1*T0 1)*c+e*(T0 0*T0 1+T0 1*T0 2)+
          3.14159265358979323847^2*(T0 1*T0 2)/4))
        (C := T0 2-(T0 1^2/6+2*(T0 1*T0 2)*c+e*(T0 1^2+T0 2^2)+3.14159265358979323847^2*T0 2^2/4))
        (by norm_num [T0, c, e]) (by norm_num [T0, c, e]) (v 0) (v 1)
      refine this.trans_eq ?_
      rw [hx, hy]
      ring
    simp only [M, Fin.sum_univ_two, id, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have : v 0*v 0*(-T0 0)+v 0*v 1*(-T0 1)+(v 1*v 0*(-T0 1)+v 1*v 1*(-T0 2)) = -(x*v 0+y*v 1) := by
      rw [hx, hy]; ring
    linarith
  intro ι _ b hb
  have h := Dominates.positive (κ := Fin 2) (κ' := Fin 2) odd_dominates (fun b c => by
      unfold S0; rw [abs_sub_comm b c, sub_right_comm 1 b c]) ![q,s] id (fun _ => rfl) M
    (by intro k l; fin_cases k <;> fin_cases l <;> rfl) zero_le_one cond b hb
  convert h using 3
  simp [M, Fin.sum_univ_two]
  ring

theorem even_base : On (fun b c => B0 b c - (T1 0*(D b*D c)+T1 1*(D b*G c+G b*D c)+T1 2*(G b*G c))) := by
  have hu := pi_lt_d20
  let M : Fin 3 → Fin 3 → ℝ := ![![-2, 0, 0], ![0, -T1 0, -T1 1], ![0, -T1 1, -T1 2]]
  have cond (v : Fin 3 → ℝ) : ∃ a : Fin 3 → ℝ, 0 ≤ 1*(2*∑ k, a k*v (id k)-∑ k, ∑ l, a k*a l*
      (![![1/2, 0, 0], ![0, π^2/16-1/2, -(π^2/8)], ![0, -(π^2/8), 5*π^2/2]] :
        Fin 3 → Fin 3 → ℝ) k l)+∑ k, ∑ l, v k*v l*M k l := by
    refine ⟨![2*v 0, T1 0*v 1+T1 1*v 2, T1 1*v 1+T1 2*v 2], ?_⟩
    set x := T1 0*v 1+T1 1*v 2 with hx
    set y := T1 1*v 1+T1 2*v 2 with hy
    let P : ℝ := 3.14159265358979323847^2
    have c3 : π^2 ≤ P := pow_le_pow_left₀ pi_pos.le hu.le 2
    have b1 := mul_nonneg (sub_nonneg.mpr c3)
      (show 0 ≤ x^2/16-x*y/4+5*y^2/2 by nlinarith [sq_nonneg (x-2*y), sq_nonneg y])
    have key : 0 ≤ (x*v 1+y*v 2)-(P*(x^2/16-x*y/4+5*y^2/2)-x^2/2) := by
      have := quadratic (A := T1 0-(P*(T1 0^2/16-T1 0*T1 1/4+5*T1 1^2/2)-T1 0^2/2))
        (B := T1 1-(P*(T1 0*T1 1/16-(T1 0*T1 2+T1 1*T1 1)/8+5*(T1 1*T1 2)/2)-T1 0*T1 1/2))
        (C := T1 2-(P*(T1 1^2/16-T1 1*T1 2/4+5*T1 2^2/2)-T1 1^2/2))
        (by norm_num [T1, P]) (by norm_num [T1, P]) (v 1) (v 2)
      refine this.trans_eq ?_
      rw [hx, hy]
      ring
    have e : (∑ k, ∑ l, v k*v l*M k l) = -2*v 0^2-(x*v 1+y*v 2) := by
      simp [M, Fin.sum_univ_three]
      rw [hx, hy]; ring
    rw [e]
    simp [Fin.sum_univ_three]
    linarith
  intro ι _ b hb
  have h := Dominates.positive (κ := Fin 3) (κ' := Fin 3) even_dominates (fun b c => by
      unfold B1; rw [abs_sub_comm b c, sub_right_comm 1 b c]) ![fun b => b-1/2,D,G] id
    (fun _ => rfl) M (by intro k l; fin_cases k <;> fin_cases l <;> rfl) zero_le_one cond b hb
  convert h using 3
  simp [M, Fin.sum_univ_three, B0]
  ring

end FejesToth.Sharp
