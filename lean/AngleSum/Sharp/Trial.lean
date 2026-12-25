import AngleSum.Checker.CertificateTrial

/-! The integer test for the one new inequality, that of dimension 38. Charts, series, rounding and
the test on the faces are those of `AngleSum.Checker`; new are the formula of the pivot and that a
tree chooses which coordinate to halve. Imports only the prelude. -/
namespace Trial.Sharp

def f := rat 43 50
def g := rat 43 900
def A := rat (-2187967) 5062500
def k1 := rat 486164 1000000
def k2 := rat 249114 1000000
def aR := rat 120048 1000000
def x1 := rat 3581 1000000
def x2 := rat 338 1000000
def r0 := rat 685039934 1000000
def r1 := rat (-179835017) 1000000
def r2 := rat 47211151 1000000

/-- A value v with D v, cos π v, sin π v, v (1-v) and cos 3π v - cos π v. -/
structure Side where
  v : T
  d : T
  k : T
  s : T
  q : T
  g : T

def side (v : T) : Side :=
  let y := sq (trig (h*v))
  let k := one - (y+y)
  let w := if center v > ((F/2 : Nat) : Int) then one - v else v
  let s := trig (h*(w+w))
  ⟨v, v-y, k, s, v*(one-v), -(times4 (k*sq s))⟩

def pivot (b c : Side) (t : T) (flipP flipOdd flipT : Bool) :=
  let u := one-b.v-c.v
  let S := half-c.v+b.v
  let P := (if flipP then -u else u) - half
  let r := trig (h*t)
  let q := sq r
  let proj := if flipT then -t else t
  let hF := half*(one+f)
  let hf := half*f
  let D := b.d*c.d
  let ss := b.s*c.s
  let C := hF*(S-P) - hf*ss
  let R := aR*(half*(S-P)) + r0*(b.q*c.q) + r1*(b.q*c.s+b.s*c.q) + r2*ss
  let E := b.v*c.v+half*g*(b.d+c.d)+half*(f-g)*(b.v*c.d+c.v*b.d)+A*D
    - x1*(b.d*c.g+b.g*c.d) - x2*(b.g*c.g)
  let W := (one-g)*((one-b.v)*(one-c.v)) - k1*((one-b.v)*c.d+b.d*(one-c.v)) + k2*D
  let odd := C*r+R*(t-r)
  (one-q)*E + q*(half+hF*(S+P)-hf*(b.k*c.k)-hf*(b.d+c.d)) + W*(proj-q) + (if flipOdd then -odd else odd)

def slack (i : Nat) (pos : Bool) (ch : Ch) :=
  let ⟨a,b,c,p,q,H,s,f,g⟩ := ch
  let t₀ := -slope g (s*H) (p*q)
  let t₁ := slope g (p*H) (s*q)
  let t₂ := slope (f*g) (q*H) (s*p)
  let x := side a
  let y := side b
  let z := side c
  a+b+c -
    pivot y z t₀ (i >= 4) false (!pos) -
    pivot x z t₁ (i >= 5) (i == 3) false -
    pivot x y t₂ (i >= 6) (i == 3) false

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

end Trial.Sharp
