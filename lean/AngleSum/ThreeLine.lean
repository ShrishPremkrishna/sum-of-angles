import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The three-line inequality of the paper.
The variables x,y,z are signed inner products. Variables a,b,c in the
kernel definitions are similarities in units of a right angle. -/

noncomputable section
namespace FejesToth

open Real

def h : ℝ := π / 2
def K (x : ℝ) : ℝ := arcsin |x| / h
def Q (a : ℝ) : ℝ := sin (h * a) ^ 2
def D (a : ℝ) : ℝ := a - Q a
def lam : ℝ := 3 / 5
def f : ℝ := 3 / 5
def J (a : ℝ) : ℝ := Q a + lam * D a
def u (b : ℝ) : ℝ := J b + f * D b / 2
def l (b : ℝ) : ℝ := 1 - J b - 3 * f * D b / 2
def w (b : ℝ) : ℝ := J b - 1 / 2 + f * D b
def S₀ (b c : ℝ) : ℝ := w (1 - |b - c|)
def P (b c : ℝ) : ℝ := w |1 - b - c|
def C (b c : ℝ) : ℝ := (S₀ b c - P b c) / 2
def B (b c : ℝ) : ℝ := (S₀ b c + P b c) / 2 - 2 * w b * w c - f^2 * D b * D c / 2

/-- Flip the other two lines to have nonnegative dot product with the
pivot. For a zero dot product either sign works. At a parallel line
the denominator vanishes and the totalized quotient is zero. -/
def projection (x y z : ℝ) : ℝ :=
  (if y * z < 0 then -(x - y * z) else x - y * z) /
  (√(1 - y^2) * √(1 - z^2))

def kernel (b c r : ℝ) : ℝ :=
  let t := arcsin r / h
  u b * u c + l b * l c * J |t| + B b c * r^2 + C b c * ((3 * r + t) / 4)

def pivot (x y z : ℝ) : ℝ := kernel (K y) (K z) (projection x y z)

def gram (x y z : ℝ) : ℝ := 1 + 2*x*y*z - x^2 - y^2 - z^2

/-- (I), in signed Gram coordinates. In particular x=y·z in the
description of the pivot opposite the first edge. -/
def I : Prop :=
  ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → 0 ≤ gram x y z →
    pivot x y z + pivot y z x + pivot z x y ≤ J (K x) + J (K y) + J (K z)

end FejesToth
