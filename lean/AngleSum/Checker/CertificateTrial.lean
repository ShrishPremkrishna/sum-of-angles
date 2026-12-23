/- The integer checker for the three-line inequality. It imports only the prelude.
What an accepted box means for real numbers is proved in `ChartSoundness`. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Trial

def F : Nat := 1 <<< 64
def B : Nat := 1 <<< 96
def W : Nat := 176
def R : Nat := 1 <<< W
def bit (i : Nat) := 1 <<< (W*i)
def slots := bit 0 + bit 26 + bit 52 + bit 78 + bit 104 + bit 22 + bit 48 +
  bit 74 + bit 100 + bit 44 + bit 70 + bit 96 + bit 66 + bit 92 + bit 88 +
  bit 21 + bit 47 + bit 73 + bit 99 + bit 43 + bit 69 + bit 95 + bit 65 +
  bit 91 + bit 87 + bit 42 + bit 68 + bit 94 + bit 64 + bit 90 + bit 86 +
  bit 63 + bit 89 + bit 85 + bit 84
def bias := slots * B
def guardDigits := ((bit 209 - 1) / (R-1)) * (B*F + F/2)
def total (p : Nat) := p % (R-1)
def mags (p : Nat) :=
  let hi := Nat.land p bias
  let neg := bias - hi
  Nat.land (p - hi) (hi - (hi >>> 96)) +
    Nat.land (2*bias - p) (neg - (neg >>> 96))

structure T where
  p : Nat
  e : Nat
  ok : Bool

def mk (p e : Nat) (ok : Bool) : T :=
  -- In [B-2^76,B+2^76) the upper bits of every digit
  -- of p+2^76 agree with B.
  ⟨p, e, ok && Nat.land (p + slots*(1 <<< 76)) (slots*(R - (1 <<< 77))) == bias⟩
def scalar (v : Int) (e : Nat := 0) : T :=
  mk ((bias : Int) + v).toNat e (v.natAbs < B)
def rat (n : Int) (d : Nat) : T := scalar (n*F / (d : Int)) 1
def one : T := scalar F
def add (a b : T) := mk (a.p+b.p-bias) (a.e+b.e) (a.ok && b.ok)
def sub (a b : T) := mk (a.p+bias-b.p) (a.e+b.e) (a.ok && b.ok)
def neg (a : T) : T := ⟨2*bias-a.p, a.e, a.ok⟩
def mul (a b : T) :=
  let v := a.p*b.p + bias*bias + guardDigits - bias*(a.p+b.p)
  let x := mags a.p
  let y := mags b.p
  let loss := total ((x*y) >>> (105*W))
  let err := loss + (total x+a.e)*b.e + total y*a.e
  mk (Nat.land (v >>> 64) (slots*(2*B-1))) ((err >>> 64)+19) (a.ok && b.ok)
instance : Add T := ⟨add⟩
instance : Sub T := ⟨sub⟩
instance : Mul T := ⟨mul⟩
instance : Neg T := ⟨neg⟩
def sq (a : T) := a*a
def center (a : T) : Int := (Nat.land a.p (R-1) : Int) - B
def radius (a : T) := total (mags a.p) - (center a).natAbs + a.e
def check (a : T) := a.ok && (center a > (radius a : Int))
def arg (m r j : Nat) : T := mk (bias + m + r * bit j) 0 true

def poly (x a b c d e : T) (tail : Nat) (test : Bool) : T :=
  let t : T := ⟨(x.p - Nat.land x.p (R-1)) + B, x.e, x.ok⟩
  let y := a+t*(b+t*(c+t*(d+t*e)))
  ⟨y.p, y.e+tail, y.ok && test⟩

def piHalf := 28976077832308491369
def h := scalar piHalf 1
def fourPi := scalar 23487124026256009811 1
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

-- Evaluate a derivative at the stored center with 32 extra bits.
def scAux (m : Int) (j : Nat) (sinc : Bool) : Nat → Int
  | 0 => 0
  | k+1 =>
    let i := 36-k
    let s := i+j
    let a : Int := if s % 2 == (if sinc then 0 else 1) then
      (if s % 4 >= 2 then -(B : Int) else (B : Int)) /
        (if sinc then ((s+1 : Nat) : Int) else 1)
      else 0
    a + (m * scAux m j sinc k) / ((F*(i+1) : Nat) : Int)

def trig (x : T) (sinc := false) :=
  let m := center x
  let r := radius x
  let c := fun j => scalar (scAux m j sinc 37 / ((fact j * (1 <<< 32) : Nat) : Int)) 2
  poly x (c 0) (c 1) (c 2) (c 3) (c 4)
    (r^5 / (20*F^3*(6*F-r)) + 1) (m.natAbs ≤ 3*F && r < 6*F)

def newton (m : Nat) : Nat → Nat
  | 0 => 8*F
  | i+1 =>
    let v := newton m i
    (v + m/v)/2

def root (x : T) (inv := false) :=
  let m := (center x).toNat
  let r := radius x
  let n := if inv then F^3/m else m*F
  let w := newton n 14
  let a : Int := (if inv then -1 else 1)
  let c := fun (j : Nat) (b : Int) => scalar ((w : Int) * b * ↑(F^j) /
    ((2^j * fact j * m^j : Nat) : Int)) (2 + F^j/m^j)
  poly x (c 0 1) (c 1 a) (c 2 (a*(a-2))) (c 3 (a*(a-2)*(a-4)))
    (c 4 (a*(a-2)*(a-4)*(a-6)))
    ((w+1)*r^5 / (m^4*(m-r))+1)
    (r < m && w*w ≤ n && n < (w+1)^2)

def atAux (u : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => B/(2*(32-k)+1) - u * atAux u k / B

def atan0 (m : Nat) : T :=
  let usePi := 2*m > F
  let t := if usePi then (m+F-2*min m F)*B/(m+F) else m*(1 <<< 32)
  let v : Int := ↑(t*atAux (t*t/B) 33 / (B*(1 <<< 32)))
  if usePi then scalar ((piHalf/2 : Nat) + if m < F then -v else v) 4 else scalar v 2

def atanT (x : T) : T :=
  let m := (center x).toNat
  let r := radius x
  let d := m*m+F*F
  let c := fun j (s : Int) => scalar (s * ↑(F^(j+2)) / ((d^j : Nat) : Int)) 1
  poly x (atan0 m) (c 1 1) (c 2 (-(m : Int)))
    (scalar ((((3*m*m : Nat) : Int)-↑(F*F))*↑(F^5) / ↑(3*d^3 : Nat)) 1)
    (c 4 ((m : Int)*(↑(F*F)-↑(m*m))))
    (r^5/(5*F^3*(F-r))+1) (center x ≥ 0 && m ≤ 3*F && r < F)

def times4 (a : T) := (a+a)+(a+a)
def slope (g a b : T) := one - fourPi * atanT (g * root (times4 a) * root (times4 b) true)

def half := scalar (F/2 : Nat)
def third := rat 1 3
def quarter := scalar (F/4 : Nat)
def lam := rat 3 5
def zero := scalar 0

-- The five tetrahedra and seven charts of the paper.
structure Ch where
  a : T
  b : T
  c : T
  p : T
  q : T
  H : T
  s : T
  f : T
  g : T

def chart (i : Nat) (x y z : T) : Ch :=
  let g := if i < 2 then one else y
  let f := if i == 6 then z else x
  let scale := if i == 6 then x else one
  let L := if i == 6 then zero else if i == 5 then (one-x)*(one-z) else one-x
  let O := if i < 2 then x*(one-y) else if i == 2 then x*sq y*(one-z)
           else if i == 3 then x*sq y else zero
  let M := if i < 2 then x*y*(one-z) else if i == 2 then x*(one-sq y)
           else if i < 5 then x*(one-sq y)*(one-z) else zero
  let D := if i < 2 then x*y*z else if i == 2 || i == 6 then x*sq y*z
           else if i == 3 then zero else x*sq y
  let w := if i == 3 then x*(one-sq y)*z else zero
  let U := if i < 4 then zero else if i == 5 then x*(one-sq y) else x*(one-sq y)*z
  let V := if i == 5 then (one-x)*z else if i == 6 then x*(one-z) else zero
  let J := if i == 6 then one-x else zero
  let a := third*(w+U)+half*(D+V)+J
  let b := a+third*U+half*M
  let c := b+L+half*V
  let Q := if i < 2 then half-quarter*y*z else if i == 2 then half-quarter*sq y*z
           else if i == 3 then half+third*half*(one-sq y)*z
           else if i == 4 then (one-sq y)*(half-third*half*z)+quarter*sq y
           else third*(one-sq y)+quarter*sq y
  let H := if i < 2 then half*(one-y)+quarter*y*z else if i == 2 then half-quarter*z
           else if i == 3 then half else quarter
  let P := if i == 6 then half*(one-z)+z*Q else L+half*(O+M+V)+quarter*D+third*(w+w+U)
  let s := P+f*(Q+sq g*H)
  let S := fun u v => u * trig (h*scale*v) true
  ⟨a,b,c,S P P,S Q (f*Q),S H (f*sq g*H),S s s,f,g⟩

def delta (v : T) := v - sq (trig (h*v))
def weight (v : T) := v-half + rat 1 5 * delta v
def u (v : T) := v - rat 1 10 * delta v
def l (v : T) := one - v - half * delta v
def target (v : T) := v - rat 2 5 * delta v
def pivot (b c t : T) (flipP flipOdd flipT : Bool) :=
  let S := weight (one-c+b)
  let v := one-b-c
  let P := weight (if flipP then -v else v)
  let r := trig (h*t)
  let C := half*(S-P)
  let q := sq r
  let proj := if flipT then -t else t
  (one-q)*(u b*u c) + q*(half+half*(S+P)-rat 3 10*(delta b+delta c))
    + lam*l b*l c*(proj-q) + (if flipOdd then -C else C)*(rat 3 4*r+quarter*t)

def slack (i : Nat) (pos : Bool) (ch : Ch) :=
  let ⟨a,b,c,p,q,H,s,f,g⟩ := ch
  let t₀ := -slope g (s*H) (p*q)
  let t₁ := slope g (p*H) (s*q)
  let t₂ := slope (f*g) (q*H) (s*p)
  target a + target b + target c -
    pivot b c t₀ (i >= 4) false (!pos) -
    pivot a c t₁ (i >= 5) (i == 3) false -
    pivot a b t₂ (i >= 6) (i == 3) false

structure Seg where
  lo : Nat
  hi : Nat
deriving Repr

structure Box where
  x : Seg
  y : Seg
  z : Seg
deriving Repr

def unitSeg : Seg := ⟨0,F⟩
def start (i : Nat) : Box :=
  ⟨unitSeg, if i == 0 || i == 2 then ⟨0,3*F/4⟩
    else if i == 1 then ⟨3*F/4,F⟩ else unitSeg,
    if i == 1 then ⟨F/4,F⟩ else unitSeg⟩

def bisect (s : Seg) (hi : Bool) : Seg :=
  let m := (s.lo+s.hi)/2
  if hi then ⟨m,s.hi⟩ else ⟨s.lo,m⟩

def cut (b : Box) (j : Nat) (hi : Bool) : Box :=
  if j%3 == 0 then {b with x := bisect b.x hi}
  else if j%3 == 1 then {b with y := bisect b.y hi}
  else {b with z := bisect b.z hi}

def decode (i path : Nat) : Nat → Box
  | 0 => start i
  | d+1 => cut (decode i path d) d (Nat.land path (1 <<< d) != 0)

def coord (s : Seg) (j : Nat) : T :=
  if s.lo == 0 then arg 0 s.hi j
  else if s.hi == F then one - arg 0 (F-s.lo) j
  else arg ((s.lo+s.hi)/2) ((s.hi-s.lo)/2) j

def face (s : Seg) := if s.lo == 0 then 1 else if s.hi == F then 2 else 0
def oddTerm (f i : Nat) := f == 0 && i%2 == 1
def coeff (p j : Nat) : Int := (Nat.land (p >>> (W*j)) (R-1) : Int) - B

def monomials : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    (List.range (5-i)).flatMap fun j =>
      (List.range (5-i-j)).map fun k => (i,j,k)

def margin (p X Y Z a b c mask group : Nat) : Int :=
  monomials.foldl (fun acc (i,j,k) =>
    if i < a || j < b || k < c then acc else
    let x := i-a
    let y := j-b
    let z := k-c
    let g := if mask == 0 then 0 else if x != 0 && Nat.land mask 1 != 0 then 1
             else if y != 0 && Nat.land mask 2 != 0 then 2
             else if z != 0 && Nat.land mask 4 != 0 then 3 else 0
    if g != group then acc else
    let v := coeff p (21*i+22*j+26*k)
    let u := if oddTerm X x || oddTerm Y y || oddTerm Z z then -(v.natAbs : Int) else v
    if x+y+z == (if g == 0 then 0 else 1) || u < 0 then acc + u else acc) 0

def passes (i : Nat) (pos : Bool) (X Y Z : Nat) (v : T) :=
  let a := (X == 1).toNat
  let perp := (i < 2 && Y == 1) || (i == 3 && Y == 2)
  let b := (perp || (i >= 2 && Y == 1 && !pos)).toNat
  let c := (i == 6 && Z == 1).toNat
  let mask := if X == 2 && perp then
                if pos || i == 3 then 3 else if Z == 1 then 7 else 0
              else if X == 1 then
                if i < 2 && Z == 2 then 5 else if i == 4 && Y == 2 then 3
                else if (i == 5 && Y == 2 && Z == 1) ||
                        (i == 6 && Y == 1 && Z == 2 && !pos) then 7 else 0
              else 0
  let good := fun k => decide (margin v.p X Y Z a b c mask k > (v.e : Int))
  v.ok && (if mask == 0 then good 0 else
    good 1 && (mask == 5 || good 2) && (mask == 3 || good 3))

def accept (i : Nat) (pos : Bool) (depth path : Nat) :=
  let b := decode i path depth
  let ch := chart i (coord b.x 21) (coord b.y 22) (coord b.z 26)
  depth ≤ 45 &&
    ((i == 6 && pos && check (ch.p*ch.q-ch.s*ch.H*sq ch.g)) ||
      passes i pos (face b.x) (face b.y) (face b.z) (slack i pos ch))

inductive Cover (i : Nat) (pos : Bool) : Nat → Nat → Prop where
  | leaf {d p} : accept i pos d p = true → Cover i pos d p
  | split {d p} : Cover i pos (d+1) p → Cover i pos (d+1) (p + (1 <<< d)) →
      Cover i pos d p

end Trial
