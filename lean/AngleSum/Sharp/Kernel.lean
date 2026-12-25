import AngleSum.LowStatements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The kernel at a pivot, its two ends, and the inequality for three lines. For fixed b, c, r the
kernel is affine in the eleven numbers of a row. Hence a mixture of two rows that satisfy the
inequality satisfies it too, and two rows are enough for all dimensions 25 to 38. The first,
`low`, is the end `AllMeasures.high` of the segment for dimensions up to 24. -/
noncomputable section
namespace FejesToth.Sharp
open Real AllMeasures

def G (b : ℝ) := cos (3*(π*b)) - cos (π*b)
def q (b : ℝ) := b*(1-b)
def s (b : ℝ) := sin (π*b)
def S0 (b c : ℝ) := (1-|b-c|-|1-b-c|)/2

structure Row where
  f : ℝ
  g : ℝ
  A : ℝ
  k1 : ℝ
  k2 : ℝ
  a : ℝ
  x1 : ℝ
  x2 : ℝ
  r0 : ℝ
  r1 : ℝ
  r2 : ℝ

namespace Row
variable (p : Row)
def E (b c : ℝ) := b*c + p.g/2*(D b+D c) + (p.f-p.g)/2*(b*D c+c*D b) + p.A*(D b*D c) -
  p.x1*(D b*G c+G b*D c) - p.x2*(G b*G c)
def W (b c : ℝ) := (1-p.g)*((1-b)*(1-c)) - p.k1*((1-b)*D c+D b*(1-c)) + p.k2*(D b*D c)
def R (b c : ℝ) := p.a*S0 b c + p.r0*(q b*q c) + p.r1*(q b*s c+s b*q c) + p.r2*(s b*s c)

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
  ⟨mix t p.f p'.f, mix t p.g p'.g, mix t p.A p'.A, mix t p.k1 p'.k1, mix t p.k2 p'.k2, mix t p.a p'.a,
    mix t p.x1 p'.x1, mix t p.x2 p'.x2, mix t p.r0 p'.r0, mix t p.r1 p'.r1, mix t p.r2 p'.r2⟩

/-- The end proved in `AllMeasures`: the function ell is 1-b-11/20 D, and R is 329/1000 C. -/
def low : Row := ⟨9/10, 9/110, high.A, 101/110*(11/20), 101/110*(11/20)^2, 329/1000*(19/10), 0, 0, 0, 0,
  -(329/1000*(9/20))⟩
/-- The certificate for dimension 38. -/
def top : Row := ⟨43/50, 43/900, -2187967/5062500, 486164/1000000, 249114/1000000, 120048/1000000,
  3581/1000000, 338/1000000, 685039934/1000000, -179835017/1000000, 47211151/1000000⟩

theorem kernel_mixed (t : ℝ) (p p' : Row) (b c r : ℝ) :
    (mixed t p p').kernel b c r = mix t (p.kernel b c r) (p'.kernel b c r) := by
  unfold Row.kernel Row.E Row.W Row.R mixed AllMeasures.C S AllMeasures.P weight mix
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

theorem D_cos (b : ℝ) : D b = b - 1/2 + cos (π*b)/2 := by
  unfold D Q h
  rw [show π*b = 2*(π/2*b) by ring, cos_two_mul]
  linear_combination -sin_sq_add_cos_sq (π/2*b)

private theorem cos_abs_pi (a : ℝ) : cos (π * |a|) = cos (π * a) := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, cos_neg]

theorem cross_C (F b c : ℝ) : AllMeasures.C F b c = (1+F)*S0 b c - F/2*(s b*s c) := by
  have e1 : cos (π*(1-|b-c|)) = -(cos (π*b)*cos (π*c)+sin (π*b)*sin (π*c)) := by
    rw [mul_sub, mul_one, cos_pi_sub, cos_abs_pi, mul_sub, cos_sub]
  have e2 : cos (π*|1-b-c|) = -(cos (π*b)*cos (π*c)-sin (π*b)*sin (π*c)) := by
    rw [cos_abs_pi, show π*(1-b-c) = π-(π*b+π*c) by ring, cos_pi_sub, cos_add]
  unfold AllMeasures.C S AllMeasures.P weight S0 s
  rw [D_cos, D_cos, e1, e2]
  ring

theorem low_kernel (b c r : ℝ) : low.kernel b c r = AllMeasures.kernel high b c r := by
  have e := cross_C (9/10) b c
  unfold Row.kernel Row.E Row.W Row.R AllMeasures.kernel even ell
  simp only [low, high]
  linear_combination -(329/1000)*(arcsin r / h - r)*e

theorem low_slack (h1 : AllMeasures.Slack 1) : low.Slack := by
  intro x y z hx hy hz hg
  have e := h1 x y z hx hy hz hg
  simp only [AllMeasures.pivot, interp, mix, sub_self, zero_mul, zero_add, one_mul] at e
  simpa only [Row.pivot, low_kernel] using e

end FejesToth.Sharp
