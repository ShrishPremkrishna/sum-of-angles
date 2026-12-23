import AngleSum.ThreeLine
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! What is proved, without proofs. The proofs are in `AngleSum.Main`.
All sums count ordered pairs, including the diagonal. K t = arcsin |t| / (π/2).
The tight frame identity is given in its equivalent quadratic form. -/

namespace FejesToth.Angles
open Real MeasureTheory
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Tight {d N : ℕ} (x : Fin N → Space d) : Prop :=
  ∀ v : Space d, ∑ i, ⟪v, x i⟫ ^ 2 = (N : ℝ) / d * ‖v‖ ^ 2

def MixedBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      (∑ i, m i) ^ 2 / d ≤
        ∑ i, ∑ j, m i * m j * (3/5 * K ⟪x i, x j⟫ + 2/5 * ⟪x i, x j⟫ ^ 2)

/-- Equality in the mixed bound forces the weighted tight frame identity, and equality for K. -/
def MixedEquality : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
      (∑ i, ∑ j, m i * m j * (3/5 * K ⟪x i, x j⟫ + 2/5 * ⟪x i, x j⟫ ^ 2)) = (∑ i, m i) ^ 2 / d →
      (∀ v : Space d, (∑ i, m i * ⟪v, x i⟫ ^ 2) = (∑ i, m i) / d * ‖v‖ ^ 2) ∧
        (∑ i, ∑ j, m i * m j * K ⟪x i, x j⟫) = (∑ i, m i) ^ 2 / d

def TightBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) → Tight x →
    (N : ℝ) ^ 2 / d ≤ ∑ i, ∑ j, K ⟪x i, x j⟫

/-- In radians. A union of identical orthonormal bases attains the right side. -/
def AngleBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) → Tight x →
    ∑ i, ∑ j, arccos |⟪x i, x j⟫| ≤ π / 2 * ((N : ℝ) ^ 2 - (N : ℝ) ^ 2 / d)

def UniversalBound : Prop :=
  ∀ {d N : ℕ}, 0 < d → ∀ (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    0.9476 * (N : ℝ) ^ 2 / d ≤ ∑ i, ∑ j, K ⟪x i, x j⟫

/-! For a Borel probability on the unit sphere the double integrals
represent two independent samples, including any coincident atoms. -/

abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : Space d) 1)

def Isotropic {d : ℕ} (μ : Measure (Sphere d)) : Prop :=
  ∀ v : Space d, (∫ x, ⟪v,(x : Space d)⟫^2 ∂μ) = ‖v‖^2 / d

def MeasureMixedBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    1 / (d:ℝ) ≤ ∫ x, ∫ y, (3/5 * K ⟪(x : Space d),(y : Space d)⟫ +
      2/5 * ⟪(x : Space d),(y : Space d)⟫^2) ∂μ ∂μ

def MeasureTightBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ → Isotropic μ →
    1 / (d:ℝ) ≤ ∫ x, ∫ y, K ⟪(x : Space d),(y : Space d)⟫ ∂μ ∂μ

def MeasureAngleBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ → Isotropic μ →
    (∫ x, ∫ y, arccos |⟪(x : Space d),(y : Space d)⟫| ∂μ ∂μ) ≤
      π/2 * (1 - 1/(d:ℝ))

def MeasureUniversalBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    0.9476 / (d:ℝ) ≤ ∫ x, ∫ y, K ⟪(x : Space d),(y : Space d)⟫ ∂μ ∂μ

end FejesToth.Angles
