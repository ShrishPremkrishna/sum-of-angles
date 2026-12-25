import AngleSum.Sharp.Kernel

/-! The kernel at a pivot with the bent functions U and V, its two ends, and the inequality for three
lines. For fixed b, c, r the kernel is affine in the numbers of a row, so a mixture of two rows that
satisfy the inequality satisfies it too. The first end, `low`, is that of `Sharp`, from dimension 24;
the second, `top`, is that of dimension 75. -/
noncomputable section
namespace FejesToth.Bent
open Real AllMeasures Sharp

/-- Symmetric about 1/2, slope about 1 at 0, height about 3/100. Equal to `3/100 q/(q+309/10000)` on
[0,1] (`V_eq`); written with a root because the integer test computes it so. -/
def V (b : ℝ) := 3/100*(1-618/625*(√(32*q b+618/625))⁻¹^2)
/-- Its antisymmetric companion. -/
def U (b : ℝ) := (1-2*b)*V b

theorem V_eq {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) : V b = 3/100*(q b/(q b+309/10000)) := by
  have hq : 0 ≤ q b := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  unfold V
  rw [inv_pow, sq_sqrt (by linarith)]
  have h1 : 32*q b+618/625 ≠ 0 := by linarith
  have h2 : q b+309/10000 ≠ 0 := by linarith
  field_simp
  ring

structure Row where
  f : ℝ
  g : ℝ
  A : ℝ
  w1 : ℝ
  w2 : ℝ
  w3 : ℝ
  w11 : ℝ
  w12 : ℝ
  w13 : ℝ
  w22 : ℝ
  w23 : ℝ
  w33 : ℝ
  x12 : ℝ
  x13 : ℝ
  x22 : ℝ
  x23 : ℝ
  x33 : ℝ
  a : ℝ
  r11 : ℝ
  r12 : ℝ
  r13 : ℝ
  r22 : ℝ
  r23 : ℝ
  r33 : ℝ

/-- The symmetric bilinear form in three functions. -/
def form (F₁ F₂ F₃ : ℝ → ℝ) (m11 m12 m13 m22 m23 m33 b c : ℝ) :=
  m11*(F₁ b*F₁ c) + m12*(F₁ b*F₂ c+F₂ b*F₁ c) + m13*(F₁ b*F₃ c+F₃ b*F₁ c) +
    m22*(F₂ b*F₂ c) + m23*(F₂ b*F₃ c+F₃ b*F₂ c) + m33*(F₃ b*F₃ c)

namespace Row
variable (p : Row)
def E (b c : ℝ) := b*c + p.g/2*(D b+D c) + (p.f-p.g)/2*(b*D c+c*D b) + p.A*(D b*D c) -
  form D G U 0 p.x12 p.x13 p.x22 p.x23 p.x33 b c
def W (b c : ℝ) := (1-p.g)*((1-b)*(1-c)) - p.w1*((1-b)*D c+D b*(1-c)) - p.w2*((1-b)*G c+G b*(1-c)) -
  p.w3*((1-b)*U c+U b*(1-c)) + form D G U p.w11 p.w12 p.w13 p.w22 p.w23 p.w33 b c
def R (b c : ℝ) := p.a*S0 b c + form q s V p.r11 p.r12 p.r13 p.r22 p.r23 p.r33 b c

/-- The kernel at a pivot. b and c are the two similarities with the pivot and r is the inner
product of the two projections. -/
def kernel (b c r : ℝ) :=
  let t := arcsin r / h
  (1-r^2)*p.E b c + r^2*(1/2+(S p.f b c+AllMeasures.P p.f b c)/2-p.f/2*(D b+D c)) +
    p.W b c*(|t|-r^2) + (AllMeasures.C p.f b c*r + p.R b c*(t-r))

def pivot (x y z : ℝ) := p.kernel (K y) (K z) (projection x y z)

/-- The inequality for three lines, in signed inner products. -/
def Slack : Prop :=
  ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → 0 ≤ gram x y z →
    p.pivot x y z + p.pivot y z x + p.pivot z x y ≤ K x + K y + K z
end Row

def mixed (t : ℝ) (p p' : Row) : Row :=
  ⟨mix t p.f p'.f, mix t p.g p'.g, mix t p.A p'.A, mix t p.w1 p'.w1, mix t p.w2 p'.w2, mix t p.w3 p'.w3,
    mix t p.w11 p'.w11, mix t p.w12 p'.w12, mix t p.w13 p'.w13, mix t p.w22 p'.w22, mix t p.w23 p'.w23,
    mix t p.w33 p'.w33, mix t p.x12 p'.x12, mix t p.x13 p'.x13, mix t p.x22 p'.x22, mix t p.x23 p'.x23,
    mix t p.x33 p'.x33, mix t p.a p'.a, mix t p.r11 p'.r11, mix t p.r12 p'.r12, mix t p.r13 p'.r13,
    mix t p.r22 p'.r22, mix t p.r23 p'.r23, mix t p.r33 p'.r33⟩

/-- The end `Sharp.low`, from dimension 24, without the bent functions. -/
def low : Row := ⟨9/10, 9/110, high.A, 101/110*(11/20), 0, 0, 101/110*(11/20)^2, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 329/1000*(19/10), 0, 0, 0, -(329/1000*(9/20)), 0, 0⟩

/-! The three weights of dimension 75: `o i` times the square of `1-b - k · (D, G, U)`. -/
def o1 : ℝ := 58812/1000000
def o2 : ℝ := 394186/1000000
def o3 : ℝ := 18915573/36500000
def l1 (b : ℝ) := 1-b + 844375/1000000*D b + 68331/1000000*G b - U b
def l2 (b : ℝ) := 1-b - 635535/1000000*D b + 16954/1000000*G b - U b
def l3 (b : ℝ) := 1-b - D b + 58485/1000000*G b + 1532461/1000000*U b

/-- The certificate for dimension 75. -/
def top : Row where
  f := 21/20
  g := 21/730
  A := 204299503/333062500
  w1 := o1*(-844375/1000000) + o2*(635535/1000000) + o3
  w2 := o1*(-68331/1000000) + o2*(-16954/1000000) + o3*(-58485/1000000)
  w3 := o1 + o2 + o3*(-1532461/1000000)
  w11 := o1*(-844375/1000000)^2 + o2*(635535/1000000)^2 + o3
  w12 := o1*(-844375/1000000)*(-68331/1000000) + o2*(635535/1000000)*(-16954/1000000) +
    o3*(-58485/1000000)
  w13 := o1*(-844375/1000000) + o2*(635535/1000000) + o3*(-1532461/1000000)
  w22 := o1*(-68331/1000000)^2 + o2*(-16954/1000000)^2 + o3*(-58485/1000000)^2
  w23 := o1*(-68331/1000000) + o2*(-16954/1000000) + o3*(-58485/1000000)*(-1532461/1000000)
  w33 := o1 + o2 + o3*(-1532461/1000000)^2
  x12 := -74835/1000000
  x13 := 1312878/1000000
  x22 := -7106/1000000
  x23 := 216453/1000000
  x33 := -1136105/1000000
  a := 478563/1000000
  r11 := 1340941017/1000000
  r12 := -327192895/1000000
  r13 := -454317627/1000000
  r22 := 80191561/1000000
  r23 := 104162222/1000000
  r33 := 209577317/1000000

theorem top_W (b c : ℝ) :
    top.W b c = o1*(l1 b*l1 c) + o2*(l2 b*l2 c) + o3*(l3 b*l3 c) := by
  unfold Row.W form top l1 l2 l3 o1 o2 o3
  ring

theorem kernel_mixed (t : ℝ) (p p' : Row) (b c r : ℝ) :
    (mixed t p p').kernel b c r = mix t (p.kernel b c r) (p'.kernel b c r) := by
  unfold Row.kernel Row.E Row.W Row.R form mixed AllMeasures.C S AllMeasures.P weight mix
  ring

theorem slack_mixed {p p' : Row} (hp : p.Slack) (hp' : p'.Slack) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (mixed t p p').Slack := by
  intro x y z hx hy hz hg
  have h0 := hp x y z hx hy hz hg
  have h1 := hp' x y z hx hy hz hg
  unfold Row.pivot at *
  simp only [kernel_mixed]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h1 ht.1]

theorem low_kernel (b c r : ℝ) : low.kernel b c r = Sharp.low.kernel b c r := by
  unfold Row.kernel Row.E Row.W Row.R form Sharp.Row.kernel Sharp.Row.E Sharp.Row.W Sharp.Row.R
  simp only [low, Sharp.low]
  ring

theorem low_slack (h1 : AllMeasures.Slack 1) : low.Slack := by
  intro x y z hx hy hz hg
  have e := Sharp.low_slack h1 x y z hx hy hz hg
  simpa only [Row.pivot, Sharp.Row.pivot, low_kernel] using e

end FejesToth.Bent
