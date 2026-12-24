import AngleSum.Statements

/-! The bound for all measures in dimensions up to a number `top`, without proofs. The words are those of
`AngleSum.LowStatements`, which has 24 in place of `top`. Again K t = arcsin |t| / (π/2), and all sums
count ordered pairs, including the diagonal. -/

namespace FejesToth.Sharp
open Real MeasureTheory FejesToth.Angles
open scoped RealInnerProductSpace

/-- Borel probability measures on the unit sphere in dimension at most top. The double integral
represents two independent samples, including any coincident atoms. -/
def MeasureBound (top : ℕ) : Prop :=
  ∀ {d : ℕ}, 0 < d → d ≤ top → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    1 / (d:ℝ) ≤ ∫ x, ∫ y, K ⟪(x : Space d),(y : Space d)⟫ ∂μ ∂μ

/-- The same in radians. -/
def MeasureAngleBound (top : ℕ) : Prop :=
  ∀ {d : ℕ}, 0 < d → d ≤ top → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    (∫ x, ∫ y, arccos |⟪(x : Space d),(y : Space d)⟫| ∂μ ∂μ) ≤ π/2 * (1 - 1/(d:ℝ))

/-- Unit vectors x i with weights m i. -/
def WeightedBound (top : ℕ) : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ≤ top → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      (∑ i, m i)^2 / d ≤ ∑ i, ∑ j, m i * m j * K ⟪x i,x j⟫

/-- The same in radians, without weights. When d divides N, evenly repeated orthonormal bases attain
the right side. -/
def AngleBound (top : ℕ) : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ≤ top → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∑ i, ∑ j, arccos |⟪x i,x j⟫| ≤ π / 2 * ((N : ℝ)^2 - (N : ℝ)^2 / d)

end FejesToth.Sharp
