import AngleSum.Sharp.Positive

/-! The kernel of a row in positive parts, for the step from dimension n to n+1. What is needed of the
row is a list of inequalities between rational numbers, `Row.Fits`. -/
noncomputable section
namespace FejesToth.Sharp
open FejesToth.Angles Real
open AllMeasures (add scale outer)

theorem cross_S (F b c : ℝ) : (AllMeasures.S F b c+AllMeasures.P F b c)/2 =
    (1+F)*B1 b c - F/2*(cos (π*b)*cos (π*c)) := by
  have cos_abs_pi (a : ℝ) : cos (π * |a|) = cos (π * a) := by
    rcases abs_choice a with h|h <;> rw [h]
    rw [mul_neg, cos_neg]
  have e1 : cos (π*(1-|b-c|)) = -(cos (π*b)*cos (π*c)+sin (π*b)*sin (π*c)) := by
    rw [mul_sub, mul_one, cos_pi_sub, cos_abs_pi, mul_sub, cos_sub]
  have e2 : cos (π*|1-b-c|) = -(cos (π*b)*cos (π*c)-sin (π*b)*sin (π*c)) := by
    rw [cos_abs_pi, show π*(1-b-c) = π-(π*b+π*c) by ring, cos_pi_sub, cos_add]
  unfold AllMeasures.S AllMeasures.P AllMeasures.weight B1
  rw [D_cos, D_cos, e1, e2]
  ring

/-! Quadratic forms in two and three functions, by leading minors. -/

theorem form2 (v w : ℝ → ℝ) {A B C : ℝ} (hA : 0 < A) (h : 0 ≤ A*C-B^2) :
    On (fun b c => A*(v b*v c)+B*(v b*w c+w b*v c)+C*(w b*w c)) := by
  intro ι _ b _
  have hh := add (scale (outer fun i => A*v (b i)+B*w (b i)) (inv_nonneg.mpr hA.le))
    (scale (outer fun i => w (b i)) (div_nonneg h hA.le))
  convert hh using 3
  field_simp
  ring

theorem form3 (u v w : ℝ → ℝ) {A B C E F : ℝ} (hA : 0 < A) (hD : 0 < A*C-B^2)
    (h : 0 ≤ (A*C-B^2)*F-A*E^2) :
    On (fun b c => A*(u b*u c)+B*(u b*v c+v b*u c)+C*(v b*v c)+E*(v b*w c+w b*v c)+F*(w b*w c)) := by
  intro ι _ b _
  have hh := add (add (scale (outer fun i => A*u (b i)+B*v (b i)) (inv_nonneg.mpr hA.le))
    (scale (outer fun i => (A*C-B^2)*v (b i)+A*E*w (b i)) (inv_nonneg.mpr (mul_pos hA hD).le)))
    (scale (outer fun i => w (b i)) (div_nonneg h hD.le))
  convert hh using 3
  field_simp
  ring

/-- The coefficients of D D' in the parts of the kernel. -/
def Row.β (p : Row) := 2*p.f*(1+p.f)+p.f*(p.f+p.g)/2
def Row.X (p : Row) := p.f^2/4-p.f*p.g-p.g^2/4-p.β-p.A

theorem On.add2 {S : ℝ → ℝ → ℝ} (hS : On S) {α : ℝ} (hα : 0 ≤ α) (v w : ℝ → ℝ) {A B C : ℝ}
    (hA : 0 < A) (h : 0 ≤ A*C-B^2) :
    On (fun b c => α*S b c+(A*(v b*v c)+B*(v b*w c+w b*v c)+C*(w b*w c))) :=
  fun b hb => AllMeasures.add (scale (hS b hb) hα) (form2 v w hA h b hb)

theorem On.add3 {S : ℝ → ℝ → ℝ} (hS : On S) {α : ℝ} (hα : 0 ≤ α) (u v w : ℝ → ℝ) {A B C E F : ℝ}
    (hA : 0 < A) (hD : 0 < A*C-B^2) (h : 0 ≤ (A*C-B^2)*F-A*E^2) :
    On (fun b c => α*S b c+(A*(u b*u c)+B*(u b*v c+v b*u c)+C*(v b*v c)+E*(v b*w c+w b*v c)+
      F*(w b*w c))) :=
  fun b hb => AllMeasures.add (scale (hS b hb) hα) (form3 u v w hA hD h b hb)

/-- The conditions on a row, for the step from n to n+1 with row function H D. -/
structure Row.Fits (p : Row) (n : ℕ) (H : ℝ) : Prop where
  n_pos : 0 < n
  tie : ((n:ℝ)-1)*p.g = 2*p.f
  f_pos : 0 ≤ 1+p.f
  a_pos : 0 ≤ p.a
  a_le : 0 ≤ 1+p.f-p.a
  H_pos : 0 ≤ H
  H_lt : H < 1/2
  k1_pos : 0 ≤ p.k1
  k2_pos : 0 < p.k2
  k2_le : p.k2 ≤ 11/20*p.k1
  w_pos : 0 ≤ (1-p.g)-p.k1^2/p.k2
  r1 : 0 < p.r0+p.a*T0 0
  r2 : 0 ≤ (p.r0+p.a*T0 0)*(p.r2+p.a*T0 2)-(p.r1+p.a*T0 1)^2
  s1 : 0 < -p.r0+(1+p.f-p.a)*T0 0
  s2 : 0 ≤ (-p.r0+(1+p.f-p.a)*T0 0)*(-p.r2-p.f/2+(1+p.f-p.a)*T0 2)-(-p.r1+(1+p.f-p.a)*T0 1)^2
  g_pos : 0 < p.g
  m1 : 0 < p.g*(((3*p.f+p.g)/2)^2-p.k2+p.X+(1+p.f)*T1 0)-(p.k1-(3*p.f+p.g)/2)^2
  m2 : 0 ≤ (p.g*(((3*p.f+p.g)/2)^2-p.k2+p.X+(1+p.f)*T1 0)-(p.k1-(3*p.f+p.g)/2)^2)*
      (p.x2+(1+p.f)*T1 2)-p.g*(p.x1+(1+p.f)*T1 1)^2
  o1 : 0 < 1/(((n:ℝ)+1)*n)*(-(1-1/n)*p.X-p.β+p.f*H+(1+p.f)/n*T1 0)-(H/((n:ℝ)+1))^2
  o2 : 0 ≤ (1/(((n:ℝ)+1)*n)*(-(1-1/n)*p.X-p.β+p.f*H+(1+p.f)/n*T1 0)-(H/((n:ℝ)+1))^2)*
      (-(1-1/n)*p.x2+(1+p.f)/n*T1 2)-1/(((n:ℝ)+1)*n)*(-(1-1/n)*p.x1+(1+p.f)/n*T1 1)^2

variable {p : Row} {n : ℕ} {H : ℝ}

private theorem ell2_nonneg (h : p.Fits n H) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ p.k1*(1-b)-p.k2*D b := by
  have he := AllMeasures.ell_nonneg hb
  unfold AllMeasures.ell at he
  rcases le_total 0 (D b) with hd|hd
  · linarith [mul_nonneg h.k1_pos he, mul_le_mul_of_nonneg_right h.k2_le hd]
  · linarith [mul_nonneg h.k1_pos (sub_nonneg.mpr hb.2), mul_nonneg h.k2_pos.le (neg_nonneg.mpr hd)]

private theorem D_le {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : D b ≤ 1 := by
  rw [D_cos]
  have := cos_le_one (π*b)
  rcases le_total b (1/2) with h|h
  · linarith
  · have : cos (π*b) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos])
      (by nlinarith [pi_pos, hb.2])
    linarith [hb.2]

/-- The part without r, with D (b-1/2)-functions written out. -/
private theorem K0_eq (hn : (n:ℝ) ≠ 0) (hn' : (n:ℝ)+1 ≠ 0) (tie : ((n:ℝ)-1)*p.g = 2*p.f) (b c : ℝ) :
    p.E b c+(1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c)/n-
      1/((n:ℝ)+1)-(H*D b*(c-1/((n:ℝ)+1))+H*D c*(b-1/((n:ℝ)+1))) =
    (1+p.f)/n*(B0 b c-(T1 0*(D b*D c)+T1 1*(D b*G c+G b*D c)+T1 2*(G b*G c)))+
      (1/(((n:ℝ)+1)*n)*((1-((n:ℝ)+1)*(b+p.f/2*D b))*(1-((n:ℝ)+1)*(c+p.f/2*D c)))+
      H/((n:ℝ)+1)*((1-((n:ℝ)+1)*(b+p.f/2*D b))*D c+D b*(1-((n:ℝ)+1)*(c+p.f/2*D c)))+
      (-(1-1/n)*p.X-p.β+p.f*H+(1+p.f)/n*T1 0)*(D b*D c)+
      (-(1-1/n)*p.x1+(1+p.f)/n*T1 1)*(D b*G c+G b*D c)+
      (-(1-1/n)*p.x2+(1+p.f)/n*T1 2)*(G b*G c)) := by
  have ec (b : ℝ) : cos (π*b) = 2*(D b-b+1/2) := by rw [D_cos]; ring
  have eg : p.f = ((n:ℝ)-1)*p.g/2 := by linarith
  rw [cross_S, ec, ec]
  unfold B0 Row.E Row.X Row.β
  rw [eg]
  generalize T1 0 = t0
  generalize T1 1 = t1
  generalize T1 2 = t2
  field_simp
  ring

private theorem K0_pos (h : p.Fits n H) : On (fun b c =>
    p.E b c+(1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c)/n-
      1/((n:ℝ)+1)-(H*D b*(c-1/((n:ℝ)+1))+H*D c*(b-1/((n:ℝ)+1)))) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.n_pos
  intro ι _ b hb
  have hh := even_base.add3 (div_nonneg h.f_pos hn.le) (fun b => 1-((n:ℝ)+1)*(b+p.f/2*D b)) D G
    (show 0 < 1/(((n:ℝ)+1)*n) by positivity) h.o1 h.o2 b hb
  simp only [K0_eq hn.ne' (by positivity) h.tie]
  exact hh

/-- The kernel in positive parts. -/
def Row.Fits.splitting (h : p.Fits n H) : Splitting n p.kernel where
  κ := Bool
  fin := inferInstance
  l i b := if i then √(1-p.g-p.k1^2/p.k2)*(1-b) else (p.k1*(1-b)-p.k2*D b)/√p.k2
  l_nonneg i b hb := by
    split_ifs
    · exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hb.2)
    · exact div_nonneg (ell2_nonneg h hb) (sqrt_nonneg _)
  η b := H*D b
  η_lt b hb := by linarith [mul_le_mul_of_nonneg_left (D_le hb) h.H_pos, h.H_lt]
  K0 b c := p.E b c+(1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c)/n-
    1/((n:ℝ)+1)-(H*D b*(c-1/((n:ℝ)+1))+H*D c*(b-1/((n:ℝ)+1)))
  K1 b c := AllMeasures.C p.f b c-p.R b c
  K2 b c := 1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c-p.W b c
  R := p.R
  p0 := K0_pos h
  p1 := by
    have hh {ι : Type} [Fintype ι] (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :=
      odd_base.add2 h.a_le q s h.s1 h.s2 b hb
    intro ι _ b hb
    convert hh b hb using 3
    dsimp only
    rw [cross_C]
    unfold Row.R
    ring
  p2 := by
    have hh {ι : Type} [Fintype ι] (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :=
      even_base.add3 h.f_pos (fun b => 1-b) D G h.g_pos h.m1 h.m2 b hb
    intro ι _ b hb
    convert hh b hb using 3
    dsimp only
    rw [cross_S]
    have ec (b : ℝ) : cos (π*b) = 2*(D b-b+1/2) := by rw [D_cos]; ring
    unfold B0 Row.E Row.W Row.X Row.β
    rw [ec, ec]
    ring
  pR := by
    have hh {ι : Type} [Fintype ι] (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :=
      odd_base.add2 h.a_pos q s h.r1 h.r2 b hb
    intro ι _ b hb
    convert hh b hb using 3
    dsimp only
    unfold Row.R
    ring
  eq b _ c _ r := by
    have hk := h.k2_pos.ne'
    have e1 := mul_self_sqrt h.w_pos
    have e2 := sq_sqrt h.k2_pos.le
    have e3 := (sqrt_pos.mpr h.k2_pos).ne'
    have hW : ∑ i : Bool, (if i then √(1-p.g-p.k1^2/p.k2)*(1-b) else (p.k1*(1-b)-p.k2*D b)/√p.k2)*
        (if i then √(1-p.g-p.k1^2/p.k2)*(1-c) else (p.k1*(1-c)-p.k2*D c)/√p.k2) = p.W b c := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [div_mul_div_comm, ← sq √p.k2, e2]
      unfold Row.W
      calc _ = (√(1-p.g-p.k1^2/p.k2)*√(1-p.g-p.k1^2/p.k2))*((1-b)*(1-c)) +
            (p.k1*(1-b)-p.k2*D b)*(p.k1*(1-c)-p.k2*D c)/p.k2 := by ring
        _ = _ := by rw [e1]; field_simp; ring
    rw [← Finset.sum_mul, hW]
    unfold Row.kernel
    ring

end FejesToth.Sharp
