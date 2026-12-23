import AngleSum.Statements

/-! What is proved for all measures in dimensions up to 24, without proofs. The proofs are in
`AngleSum/AllMeasures`. The first part states the two inequalities for three lines.
Again K t = arcsin |t| / (π/2), and all sums count ordered pairs, including the diagonal. -/

noncomputable section
namespace FejesToth.AllMeasures
open Real

structure Endpt where
  f : ℝ
  g : ℝ
  rho : ℝ
  eta : ℝ

/-- The two ends of the segment, `G⁰` and `G¹` in the paper. -/
def low : Endpt := ⟨1/4, 1/2, 59/100, 7/50⟩
def high : Endpt := ⟨9/10, 9/110, 329/1000, 14/25⟩
def endpoint (e : Bool) := if e then high else low

def Endpt.A (p : Endpt) := p.f^2/4 - p.f*p.g - p.g^2/4 - p.eta
def weight (F b : ℝ) := b-1/2 + F*D b
def ell (b : ℝ) := 1-b-11/20*D b
def S (F b c : ℝ) := weight F (1-|b-c|)
def P (F b c : ℝ) := weight F |1-b-c|
def C (F b c : ℝ) := (S F b c - P F b c)/2
def even (F G A b c : ℝ) :=
  b*c + G/2*(D b+D c) + (F-G)/2*(b*D c+c*D b) + A*D b*D c

def kernel (p : Endpt) (b c r : ℝ) :=
  let t := arcsin r / h
  (1-r^2)*even p.f p.g p.A b c +
    r^2*(1/2+(S p.f b c+P p.f b c)/2-p.f/2*(D b+D c)) +
    (1-p.g)*ell b*ell c*(|t|-r^2) + C p.f b c*((1-p.rho)*r+p.rho*t)

def mix (s x y : ℝ) := (1-s)*x+s*y
def interp (s b c r : ℝ) := mix s (kernel low b c r) (kernel high b c r)
def pivot (s x y z : ℝ) := interp s (K y) (K z) (projection x y z)
/-- The inequality for three lines at the point s of the segment, in signed inner products.
`Slack 0` is Proposition 4.1 for `G⁰` and `Slack 1` for `G¹`. -/
def Slack (s : ℝ) : Prop :=
  ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → 0 ≤ gram x y z →
    pivot s x y z + pivot s y z x + pivot s z x y ≤ K x + K y + K z

end FejesToth.AllMeasures

namespace FejesToth.Angles
open Real MeasureTheory
open scoped RealInnerProductSpace

/-- Unit vectors x i with weights m i in dimension at most 24. -/
def LowBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ≤ 24 → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      (∑ i, m i)^2 / d ≤ ∑ i, ∑ j, m i * m j * K ⟪x i,x j⟫

/-- The same in radians, without weights. When d divides N, evenly repeated orthonormal bases attain
the right side. -/
def LowAngleBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ≤ 24 → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∑ i, ∑ j, arccos |⟪x i,x j⟫| ≤ π / 2 * ((N : ℝ)^2 - (N : ℝ)^2 / d)

/-- Borel probability measures on the unit sphere. -/
def MeasureLowBound : Prop :=
  ∀ {d : ℕ}, 0 < d → d ≤ 24 → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    1 / (d:ℝ) ≤ ∫ x, ∫ y, K ⟪(x : Space d),(y : Space d)⟫ ∂μ ∂μ

/-- The same in radians. -/
def MeasureLowAngleBound : Prop :=
  ∀ {d : ℕ}, 0 < d → d ≤ 24 → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    (∫ x, ∫ y, arccos |⟪(x : Space d),(y : Space d)⟫| ∂μ ∂μ) ≤ π/2 * (1 - 1/(d:ℝ))

end FejesToth.Angles
