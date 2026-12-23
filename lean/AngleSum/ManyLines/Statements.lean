import AngleSum.Statements

/-! What is proved about the sum of angles for at most twice as many lines as the dimension, without
proofs. The proofs are in `AngleSum.ManyLines.Main`.

A unit vector stands for the line through it, and `arccos |⟪x, y⟫|` is the acute angle between two
lines, in radians. As in `AngleSum.ThreeLine`, K t = arcsin |t| / (π/2), so that K ⟪x, y⟫ is 1 minus
that angle in units of a right angle. All sums here run over the pairs i < j, each counted once.
Vectors may repeat. -/

namespace FejesToth.ManyLines
open Real Module
open scoped RealInnerProductSpace

/-- The sum of a function of the inner product over all pairs i < j. -/
noncomputable def pairSum {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ℝ → ℝ) (x : ι → E) : ℝ :=
  ∑ i, ∑ j with i < j, f ⟪x i, x j⟫

/-- Theorem 1: N unit vectors in dimension d satisfy N ≤ d + ∑ K ⟪x i, x j⟫. There is no condition
on N or d. -/
def EnergyBound.{u, v} : Prop :=
  ∀ {ι : Type u} {E : Type v} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : ι → E), (∀ i, ‖x i‖ = 1) →
      (Fintype.card ι : ℝ) ≤ finrank ℝ E + pairSum K x

/-- The basis e repeated in turn: e 0, ..., e (d-1), e 0, e 1, ... -/
def repeated {d : ℕ} {E : Type*} (hd : 0 < d) (e : Fin d → E) (N : ℕ) (i : Fin N) : E :=
  e ⟨i % d, Nat.mod_lt _ hd⟩

/-- Fejes Tóth's conjecture for N ≤ 2d lines: the repeated orthonormal basis has the largest sum of
acute angles. -/
def AngleMaximum.{v} : Prop :=
  ∀ {d N : ℕ} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hd : 0 < d), N ≤ 2 * d →
    ∀ e : OrthonormalBasis (Fin d) ℝ E, ∀ x : Fin N → E, (∀ i, ‖x i‖ = 1) →
      pairSum (fun t => arccos |t|) x ≤ pairSum (fun t => arccos |t|) (repeated hd e N)

/-- For d ≤ N ≤ 2d the repeated basis consists of unit vectors and has this sum: all but N - d of the
N(N-1)/2 pairs are perpendicular. By `AngleMaximum` it is the largest sum, so the maximum is attained. -/
def AngleValue.{v} : Prop :=
  ∀ {d N : ℕ} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hd : 0 < d), d ≤ N →
    N ≤ 2 * d → ∀ e : OrthonormalBasis (Fin d) ℝ E,
      (∀ i, ‖repeated hd e N i‖ = 1) ∧ pairSum (fun t => arccos |t|) (repeated hd e N) =
        ((N : ℝ) * (N - 1) / 2 - (N - d)) * (π / 2)

end FejesToth.ManyLines
