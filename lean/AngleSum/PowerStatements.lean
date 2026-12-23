import AngleSum.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! What is proved about powers of the angle, without proofs. The proofs are in `AngleSum/Powers`.
All sums count ordered pairs, including the diagonal, and all powers have a real exponent p ≥ 7/6.
A unit vector stands for the line through it, so x and -x are the same line. -/

noncomputable section
namespace FejesToth.Angles
open Real MeasureTheory
open scoped RealInnerProductSpace

/-- The angle between the lines through two unit vectors, as a fraction of a right angle.
It is 0 when the lines are equal and 1 when they are perpendicular. -/
def lineAngle {d : ℕ} (x y : Space d) : ℝ := arccos |⟪x, y⟫| / (π / 2)

/-- The unit vectors x and e span the same line. -/
def SameLine {d : ℕ} (x e : Space d) : Prop := x = e ∨ x = -e

/-- The inequality in one variable. It is strict except at y = 0 and y = 1. -/
def PowerScalar : Prop :=
  ∀ p y : ℝ, 7/6 ≤ p → 0 ≤ y → y ≤ 1 →
    y ^ p ≤ 3/5 * y + 2/5 * sin (π * y / 2) ^ 2 ∧
    (0 < y → y < 1 → y ^ p < 3/5 * y + 2/5 * sin (π * y / 2) ^ 2)

/-- Finitely many unit vectors x i with weights m i. -/
def PowerBound : Prop :=
  ∀ {d N : ℕ} (p : ℝ), 0 < d → 7/6 ≤ p → ∀ x : Fin N → Space d, (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      ∑ i, ∑ j, m i * m j * lineAngle (x i) (x j) ^ p ≤ (∑ i, m i) ^ 2 * (1 - 1 / (d : ℝ))

open scoped Classical in
/-- Equality holds exactly when there is an orthonormal basis e 1, ..., e d such that every vector
of positive weight lies on one of the d lines through the basis vectors, and these lines carry
equal weight. -/
def PowerEquality : Prop :=
  ∀ {d N : ℕ} (p : ℝ), 0 < d → 7/6 ≤ p → ∀ x : Fin N → Space d, (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      (∑ i, ∑ j, m i * m j * lineAngle (x i) (x j) ^ p = (∑ i, m i) ^ 2 * (1 - 1 / (d : ℝ)) ↔
        ∃ e : OrthonormalBasis (Fin d) ℝ (Space d),
          (∀ i, 0 < m i → ∃ k, SameLine (x i) (e k)) ∧
          ∀ k, ∑ i with SameLine (x i) (e k), m i = (∑ i, m i) / d)

/-- Borel probability measures on the unit sphere. -/
def MeasurePowerBound : Prop :=
  ∀ {d : ℕ} (p : ℝ), 0 < d → 7/6 ≤ p → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    ∫ x, ∫ y, lineAngle (x : Space d) (y : Space d) ^ p ∂μ ∂μ ≤ 1 - 1 / (d : ℝ)

/-- Equality holds exactly when there is an orthonormal basis e 1, ..., e d such that each pair
{e k, -e k} has measure 1/d. -/
def MeasurePowerEquality : Prop :=
  ∀ {d : ℕ} (p : ℝ), 0 < d → 7/6 ≤ p → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    (∫ x, ∫ y, lineAngle (x : Space d) (y : Space d) ^ p ∂μ ∂μ = 1 - 1 / (d : ℝ) ↔
      ∃ e : OrthonormalBasis (Fin d) ℝ (Space d),
        ∀ k, μ {x : Sphere d | SameLine (x : Space d) (e k)} = 1 / (d : ENNReal))

end FejesToth.Angles
