import AngleSum.Bent.Base
import AngleSum.Bent.Weights
import AngleSum.Sharp.Split

/-! The kernel of a row in positive parts, for the step from dimension n to n+1. What is needed of the
row is that four symmetric matrices of rational numbers are positive, `Row.Fits`, and that its W is a
sum of squares of nonnegative weights. -/
noncomputable section
namespace FejesToth.Bent
open FejesToth.Angles Real
open Sharp hiding Row low low_slack slack_mixed mixed kernel_mixed low_kernel top
open AllMeasures (add scale outer mix)

/-- A symmetric 3x3 matrix, upper triangle by rows, is positive: leading minors. -/
def Pos3 (A B E C G F : ℝ) : Prop :=
  0 < A ∧ 0 < A*C-B^2 ∧ 0 ≤ A*C*F+2*B*E*G-A*G^2-C*E^2-F*B^2

theorem form_pos (u v w : ℝ → ℝ) {A B E C G F : ℝ} (h : Pos3 A B E C G F) :
    On (form u v w A B E C G F) := by
  obtain ⟨hA, hD, h⟩ := h
  intro ι _ b _
  have hh := add (add (scale (outer fun i => A*u (b i)+B*v (b i)+E*w (b i)) (inv_nonneg.mpr hA.le))
    (scale (outer fun i => (A*C-B^2)*v (b i)+(A*G-B*E)*w (b i)) (inv_nonneg.mpr (mul_pos hA hD).le)))
    (scale (outer fun i => w (b i)) (div_nonneg h hD.le))
  convert hh using 3
  unfold form
  field_simp
  ring

namespace Row
variable (p : Row)
/-- The coefficients of D D' in the parts of the kernel. -/
def β := 2*p.f*(1+p.f)+p.f*(p.f+p.g)/2
def X := p.f^2/4-p.f*p.g-p.g^2/4-p.β-p.A
def μ := (3*p.f+p.g)/2

/-- The conditions on a row, for the step from n to n+1. -/
structure Fits (n : ℕ) : Prop where
  n_pos : 0 < n
  tie : ((n:ℝ)-1)*p.g = 2*p.f
  f_pos : 0 ≤ 1+p.f
  g_pos : 0 < p.g
  a_pos : 0 ≤ p.a
  a_le : 0 ≤ 1+p.f-p.a
  r : Pos3 (p.r11+p.a*T 0) (p.r12+p.a*T 1) (p.r13+p.a*T 2) (p.r22+p.a*T 3) (p.r23+p.a*T 4)
    (p.r33+p.a*T 5)
  k1 : Pos3 ((1+p.f-p.a)*T 0-p.r11) ((1+p.f-p.a)*T 1-p.r12) ((1+p.f-p.a)*T 2-p.r13)
    ((1+p.f-p.a)*T 3-p.r22-p.f/2) ((1+p.f-p.a)*T 4-p.r23) ((1+p.f-p.a)*T 5-p.r33)
  k0 : Pos3 ((1+p.f)/n*P 0-(1-1/n)*p.X-p.β) ((1+p.f)/n*P 1-(1-1/n)*p.x12)
    ((1+p.f)/n*P 2-(1-1/n)*p.x13) ((1+p.f)/n*P 3-(1-1/n)*p.x22) ((1+p.f)/n*P 4-(1-1/n)*p.x23)
    ((1+p.f)/n*P 5-(1-1/n)*p.x33)
  /-- The 4x4 matrix with corner g, after one elimination step. -/
  k2 : Pos3 (p.g*(p.μ^2-p.w11+p.X+(1+p.f)*P 0)-(p.w1-p.μ)^2)
    (p.g*(-p.w12+p.x12+(1+p.f)*P 1)-(p.w1-p.μ)*p.w2)
    (p.g*(-p.w13+p.x13+(1+p.f)*P 2)-(p.w1-p.μ)*p.w3)
    (p.g*(-p.w22+p.x22+(1+p.f)*P 3)-p.w2^2)
    (p.g*(-p.w23+p.x23+(1+p.f)*P 4)-p.w2*p.w3)
    (p.g*(-p.w33+p.x33+(1+p.f)*P 5)-p.w3^2)

/-- The part of the kernel without r, and the part with r². -/
def K0 (n : ℕ) (b c : ℝ) :=
  p.E b c+(1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c)/n-1/((n:ℝ)+1)
def K2 (b c : ℝ) :=
  1/2+(AllMeasures.S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)-p.E b c-p.W b c

variable {p} {n : ℕ}

private theorem cos_D (b : ℝ) : cos (π*b) = 2*(D b-b+1/2) := by rw [D_cos]; ring

private theorem K0_eq (hn : (n:ℝ) ≠ 0) (hn' : (n:ℝ)+1 ≠ 0) (tie : ((n:ℝ)-1)*p.g = 2*p.f) (b c : ℝ) :
    p.K0 n b c = (1+p.f)/n*(B0 b c-form D G U (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) b c)+
      1/(((n:ℝ)+1)*n)*((1-((n:ℝ)+1)*(b+p.f/2*D b))*(1-((n:ℝ)+1)*(c+p.f/2*D c)))+
      form D G U ((1+p.f)/n*P 0-(1-1/n)*p.X-p.β) ((1+p.f)/n*P 1-(1-1/n)*p.x12)
        ((1+p.f)/n*P 2-(1-1/n)*p.x13) ((1+p.f)/n*P 3-(1-1/n)*p.x22) ((1+p.f)/n*P 4-(1-1/n)*p.x23)
        ((1+p.f)/n*P 5-(1-1/n)*p.x33) b c := by
  have eg : p.f = ((n:ℝ)-1)*p.g/2 := by linarith
  unfold K0
  rw [cross_S, cos_D, cos_D]
  unfold B0 E form X β
  rw [eg]
  generalize P 0 = t0
  generalize P 1 = t1
  generalize P 2 = t2
  generalize P 3 = t3
  generalize P 4 = t4
  generalize P 5 = t5
  field_simp
  ring

private theorem K0_pos (h : p.Fits n) : On (p.K0 n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.n_pos
  intro ι _ b hb
  simp only [K0_eq hn.ne' (by positivity) h.tie]
  exact add (add (scale (ant_base b hb) (div_nonneg h.f_pos hn.le))
    (scale (outer fun i => 1-((n:ℝ)+1)*(b i+p.f/2*D (b i))) (by positivity))) (form_pos D G U h.k0 b hb)

private theorem K2_eq (hg : p.g ≠ 0) (b c : ℝ) :
    p.K2 b c = (1+p.f)*(B0 b c-form D G U (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) b c)+
      1/p.g*((p.g*(1-b)+(p.w1-p.μ)*D b+p.w2*G b+p.w3*U b)*
        (p.g*(1-c)+(p.w1-p.μ)*D c+p.w2*G c+p.w3*U c))+
      1/p.g*form D G U (p.g*(p.μ^2-p.w11+p.X+(1+p.f)*P 0)-(p.w1-p.μ)^2)
        (p.g*(-p.w12+p.x12+(1+p.f)*P 1)-(p.w1-p.μ)*p.w2)
        (p.g*(-p.w13+p.x13+(1+p.f)*P 2)-(p.w1-p.μ)*p.w3)
        (p.g*(-p.w22+p.x22+(1+p.f)*P 3)-p.w2^2)
        (p.g*(-p.w23+p.x23+(1+p.f)*P 4)-p.w2*p.w3)
        (p.g*(-p.w33+p.x33+(1+p.f)*P 5)-p.w3^2) b c := by
  unfold K2
  rw [cross_S, cos_D, cos_D]
  unfold B0 E W form X β μ
  generalize P 0 = t0
  generalize P 1 = t1
  generalize P 2 = t2
  generalize P 3 = t3
  generalize P 4 = t4
  generalize P 5 = t5
  field_simp
  ring

private theorem K2_pos (h : p.Fits n) : On p.K2 := by
  intro ι _ b hb
  simp only [K2_eq h.g_pos.ne']
  have hg := (one_div_pos.mpr h.g_pos).le
  exact add (add (scale (ant_base b hb) h.f_pos)
    (scale (outer fun i => p.g*(1-b i)+(p.w1-p.μ)*D (b i)+p.w2*G (b i)+p.w3*U (b i)) hg))
    (scale (form_pos D G U h.k2 b hb) hg)

private theorem K1_pos (h : p.Fits n) : On (fun b c => AllMeasures.C p.f b c-p.R b c) := by
  intro ι _ b hb
  have hh := add (scale (sym_base b hb) h.a_le) (form_pos Sharp.q s V h.k1 b hb)
  convert hh using 3
  dsimp only
  rw [cross_C]
  unfold R form
  ring

private theorem R_pos (h : p.Fits n) : On p.R := by
  intro ι _ b hb
  have hh := add (scale (sym_base b hb) h.a_pos) (form_pos Sharp.q s V h.r b hb)
  convert hh using 3
  unfold R form
  ring

/-- The kernel in positive parts. -/
def Fits.splitting (h : p.Fits n) {κ : Type} [Fintype κ] (l : κ → ℝ → ℝ)
    (hl : ∀ i, ∀ b ∈ Set.Icc (0:ℝ) 1, 0 ≤ l i b) (hW : ∀ b c, ∑ i, l i b*l i c = p.W b c) :
    Splitting n p.kernel where
  κ := κ
  fin := inferInstance
  l := l
  l_nonneg := hl
  η _ := 0
  η_lt _ _ := by norm_num
  K0 := p.K0 n
  K1 b c := AllMeasures.C p.f b c-p.R b c
  K2 := p.K2
  R := p.R
  p0 := K0_pos h
  p1 := K1_pos h
  p2 := K2_pos h
  pR := R_pos h
  eq b _ c _ r := by
    rw [← Finset.sum_mul, hW]
    unfold Row.kernel K0 K2
    ring
end Row

/-! The weights of a mixture of the two ends. -/

theorem low_W (b c : ℝ) : low.W b c = 101/110*(AllMeasures.ell b*AllMeasures.ell c) := by
  unfold Row.W form low AllMeasures.ell
  ring

theorem mixed_W (t : ℝ) (p p' : Row) (b c : ℝ) :
    (mixed t p p').W b c = mix t (p.W b c) (p'.W b c) := by
  unfold Row.W form mixed mix
  ring

def weights (t : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun b => √((1-t)*(101/110))*AllMeasures.ell b, fun b => √(t*o1)*l1 b, fun b => √(t*o2)*l2 b,
    fun b => √(t*o3)*l3 b]

theorem weights_nonneg (t : ℝ) (i : Fin 4) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) : 0 ≤ weights t i b := by
  fin_cases i
  · exact mul_nonneg (sqrt_nonneg _) (AllMeasures.ell_nonneg hb)
  · exact mul_nonneg (sqrt_nonneg _) (l1_nonneg hb)
  · exact mul_nonneg (sqrt_nonneg _) (l2_nonneg hb)
  · exact mul_nonneg (sqrt_nonneg _) (l3_nonneg hb)

theorem weights_sum {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (b c : ℝ) :
    ∑ i, weights t i b*weights t i c = (mixed t low top).W b c := by
  have e0 := mul_self_sqrt (show 0 ≤ (1-t)*(101/110) by linarith [ht.2])
  have e1 := mul_self_sqrt (show 0 ≤ t*o1 from mul_nonneg ht.1 (by norm_num [o1]))
  have e2 := mul_self_sqrt (show 0 ≤ t*o2 from mul_nonneg ht.1 (by norm_num [o2]))
  have e3 := mul_self_sqrt (show 0 ≤ t*o3 from mul_nonneg ht.1 (by norm_num [o3]))
  rw [mixed_W, low_W, top_W, Fin.sum_univ_four]
  simp only [weights, Matrix.cons_val]
  unfold mix
  linear_combination AllMeasures.ell b*AllMeasures.ell c*e0+l1 b*l1 c*e1+l2 b*l2 c*e2+l3 b*l3 c*e3

theorem split_mixed {t : ℝ} {n : ℕ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : (mixed t low top).Fits n) :
    Nonempty (Splitting n (mixed t low top).kernel) :=
  ⟨h.splitting (weights t) (weights_nonneg t) (weights_sum ht)⟩

end FejesToth.Bent
