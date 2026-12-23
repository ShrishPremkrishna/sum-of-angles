import AngleSum.Checker.CertificateSound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Real counterpart of the arithmetic in Trial.chart, Trial.pivot and Trial.slack.
The branch flags are fixed *before* evaluating at a point, even on a zero face. -/
noncomputable section
namespace FejesToth.Charts
open Real

def slope (g a b : ℝ) : ℝ := 1 - 4 / π * arctan (g * √(4*a) * (√(4*b))⁻¹)

structure Ch where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  H : ℝ
  s : ℝ
  f : ℝ
  g : ℝ

structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  P : ℝ
  Q : ℝ
  H : ℝ
  f : ℝ
  g : ℝ
  scale : ℝ

def params (i : ℕ) (x y z : ℝ) : Params :=
  let g := if i < 2 then 1 else y
  let f := if i == 6 then z else x
  let scale := if i == 6 then x else 1
  let L := if i == 6 then 0 else if i == 5 then (1-x)*(1-z) else 1-x
  let O := if i < 2 then x*(1-y) else if i == 2 then x*y^2*(1-z)
           else if i == 3 then x*y^2 else 0
  let M := if i < 2 then x*y*(1-z) else if i == 2 then x*(1-y^2)
           else if i < 5 then x*(1-y^2)*(1-z) else 0
  let D := if i < 2 then x*y*z else if i == 2 || i == 6 then x*y^2*z
           else if i == 3 then 0 else x*y^2
  let w := if i == 3 then x*(1-y^2)*z else 0
  let U := if i < 4 then 0 else if i == 5 then x*(1-y^2) else x*(1-y^2)*z
  let V := if i == 5 then (1-x)*z else if i == 6 then x*(1-z) else 0
  let J := if i == 6 then 1-x else 0
  let a := 1/3*(w+U)+1/2*(D+V)+J
  let b := a+1/3*U+1/2*M
  let c := b+L+1/2*V
  let Q := if i < 2 then 1/2-1/4*y*z else if i == 2 then 1/2-1/4*y^2*z
           else if i == 3 then 1/2+1/3* (1/2)*(1-y^2)*z
           else if i == 4 then (1-y^2)*(1/2-1/3*(1/2)*z)+1/4*y^2
           else 1/3*(1-y^2)+1/4*y^2
  let H := if i < 2 then 1/2*(1-y)+1/4*y*z else if i == 2 then 1/2-1/4*z
           else if i == 3 then 1/2 else 1/4
  let P := if i == 6 then 1/2*(1-z)+z*Q else L+1/2*(O+M+V)+1/4*D+1/3*(w+w+U)
  ⟨a,b,c,P,Q,H,f,g,scale⟩

def Params.s (v : Params) := v.P + v.f*(v.Q+v.g^2*v.H)

def Params.toCh (v : Params) : Ch :=
  let S := fun u t => u * sinc (h*v.scale*t)
  ⟨v.a,v.b,v.c,S v.P v.P,S v.Q (v.f*v.Q),S v.H (v.f*v.g^2*v.H),
    S v.s v.s,v.f,v.g⟩

def chart (i : ℕ) (x y z : ℝ) : Ch := (params i x y z).toCh

def pivot (b c t : ℝ) (flipP flipOdd flipT : Bool) :=
  let S := w (1-c+b)
  let v := 1-b-c
  let P := w (if flipP then -v else v)
  let r := sin (h*t)
  let C := 1/2*(S-P)
  let q := r^2
  let proj := if flipT then -t else t
  (1-q)*(u b*u c) + q*(1/2+1/2*(S+P)-3/10*(D b+D c))
    + lam*l b*l c*(proj-q) + (if flipOdd then -C else C)*(3/4*r+1/4*t)

def Ch.t₀ (v : Ch) := -slope v.g (v.s*v.H) (v.p*v.q)
def Ch.t₁ (v : Ch) := slope v.g (v.p*v.H) (v.s*v.q)
def Ch.t₂ (v : Ch) := slope (v.f*v.g) (v.q*v.H) (v.s*v.p)

def slack (i : ℕ) (pos : Bool) (v : Ch) : ℝ :=
  J v.a + J v.b + J v.c -
    pivot v.b v.c v.t₀ (i >= 4) false (!pos) -
    pivot v.a v.c v.t₁ (i >= 5) (i == 3) false -
    pivot v.a v.b v.t₂ (i >= 6) (i == 3) false

def domain (i : ℕ) (x y z : ℝ) : Prop :=
  x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
    (i = 0 ∨ i = 2 → y ≤ 3/4) ∧ (i = 1 → 3/4 ≤ y ∧ 1/4 ≤ z)

def Certified : Prop := ∀ i : ℕ, i < 7 → ∀ pos : Bool, (i = 3 → pos = false) →
  ∀ x y z : ℝ, domain i x y z →
    let v := chart i x y z
    (i = 6 ∧ pos = true ∧ 0 < v.p*v.q-v.s*v.H*v.g^2) ∨ 0 ≤ slack i pos v

end FejesToth.Charts
