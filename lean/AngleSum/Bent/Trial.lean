import AngleSum.Checker.CertificateTrial

/-! The integer test for the inequality of dimension 75. Charts, series, rounding and the test on the
faces are those of `AngleSum.Checker`; new is the formula of the pivot, with the two functions that
bend sharply near 0 and 1. A tree chooses which coordinate to halve. Imports only the prelude. -/
namespace Trial.Bent

def mil (n : Int) := rat n 1000000

def f := rat 21 20
def g := rat 21 730
def hf := rat 21 40
def hF := rat 41 40
def hg := rat 21 1460
def hd := rat 1491 2920
def ng := rat 709 730
def A := rat 204299503 333062500
def aR := mil 478563
def x12 := mil (-74835)
def x13 := mil 1312878
def x22 := mil (-7106)
def x23 := mil 216453
def x33 := mil (-1136105)
def r11 := mil 1340941017
def r12 := mil (-327192895)
def r13 := mil (-454317627)
def r22 := mil 80191561
def r23 := mil 104162222
def r33 := mil 209577317
def o1 := mil 58812
def o2 := mil 394186
def o3 := rat 18915573 36500000
def dl := rat 3 100
/-- V = dl q/(q+dl(1+dl)), written with 32 (q+dl(1+dl)) = 32 q + eta, since a digit holds at most 2^12. -/
def scale := rat 32 1
def eta := rat 618 625

/-- A value v with cos π v, the functions D, cos 3π v - cos π v, U and v (1-v), sin π v, V,
the three weights, and a linear form of v. -/
structure Side where
  v : T
  k : T
  d : T
  g : T
  u : T
  q : T
  s : T
  w : T
  l1 : T
  l2 : T
  l3 : T
  m : T

def side (v : T) : Side :=
  let e := one - v
  let y := sq (trig (h*v))
  let k := one - (y+y)
  let w := if center v > ((F/2 : Nat) : Int) then e else v
  let s := trig (h*(w+w))
  let q := v*e
  let w := dl*(one - eta*sq (root (scale*q+eta) true))
  let d := v-y
  let g := -(times4 (k*sq s))
  let u := (e-v)*w
  ⟨v, k, d, g, u, q, s, w,
    e + mil 844375*d + mil 68331*g - u,
    e - mil 635535*d + mil 16954*g - u,
    e - d + mil 58485*g + mil 1532461*u,
    hg + hd*v⟩

/-- The three quadratic forms applied to one side. -/
structure Left where
  d : T
  g : T
  u : T
  q : T
  s : T
  w : T
  l1 : T
  l2 : T
  l3 : T

def left (b : Side) : Left :=
  ⟨A*b.d - x12*b.g - x13*b.u + b.m, -(x12*b.d + x22*b.g + x23*b.u), -(x13*b.d + x23*b.g + x33*b.u),
    r11*b.q + r12*b.s + r13*b.w, r12*b.q + r22*b.s + r23*b.w, r13*b.q + r23*b.s + r33*b.w,
    o1*b.l1, o2*b.l2, o3*b.l3⟩

def pivot (b : Side) (l : Left) (c : Side) (t : T) (flipP flipOdd flipT : Bool) :=
  let u := one-b.v-c.v
  let S := half-c.v+b.v
  let P := (if flipP then -u else u) - half
  let r := trig (h*t)
  let q := sq r
  let proj := if flipT then -t else t
  let C := hF*(S-P) - hf*(b.s*c.s)
  let R := aR*(half*(S-P)) + (l.q*c.q + l.s*c.s + l.w*c.w)
  let E := b.v*c.v + b.d*c.m + (l.d*c.d + l.g*c.g + l.u*c.u)
  let W := l.l1*c.l1 + l.l2*c.l2 + l.l3*c.l3
  let odd := C*r+R*(t-r)
  (one-q)*E + q*(half+hF*(S+P)-hf*(b.k*c.k+(b.d+c.d))) + W*(proj-q) + (if flipOdd then -odd else odd)

def slack (i : Nat) (pos : Bool) (ch : Ch) :=
  let ⟨a,b,c,p,q,H,s,f,g⟩ := ch
  let t₀ := -slope g (s*H) (p*q)
  let t₁ := slope g (p*H) (s*q)
  let t₂ := slope (f*g) (q*H) (s*p)
  let x := side a
  let y := side b
  let z := side c
  let l := left x
  a+b+c -
    pivot y (left y) z t₀ (i >= 4) false (!pos) -
    pivot x l z t₁ (i >= 5) (i == 3) false -
    pivot x l y t₂ (i >= 6) (i == 3) false

def accept (i : Nat) (pos : Bool) (depth : Nat) (b : Box) :=
  let ch := chart i (coord b.x 21) (coord b.y 22) (coord b.z 26)
  depth ≤ 45 &&
    ((i == 6 && pos && check (ch.p*ch.q-ch.s*ch.H*sq ch.g)) ||
      passes i pos (face b.x) (face b.y) (face b.z) (slack i pos ch))

/-- A subdivision of the box b at the given depth. `split j` halves coordinate j. -/
inductive Cover (i : Nat) (pos : Bool) : Nat → Box → Prop where
  | leaf {d b} : accept i pos d b = true → Cover i pos d b
  | split {d b} (j : Nat) : Cover i pos (d+1) (cut b j false) → Cover i pos (d+1) (cut b j true) →
      Cover i pos d b

end Trial.Bent
