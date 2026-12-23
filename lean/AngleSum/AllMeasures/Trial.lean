import AngleSum.Checker.CertificateTrial

/-! Integer tests for the two ends of the segment. The branch flags and the
geometric part of the test are shared with the mixed certificate. -/
namespace Trial.AllMeasures

def f (high : Bool) := if high then rat 9 10 else quarter
def g (high : Bool) := if high then rat 9 110 else half
def rho (high : Bool) := if high then rat 329 1000 else rat 59 100
def eta (high : Bool) := if high then rat 14 25 else rat 7 50

def weight (high : Bool) (v : T) := v-half + f high * delta v
def ell (v : T) := one - v - rat 11 20 * delta v
def pivot (high : Bool) (b c t : T) (flipP flipOdd flipT : Bool) :=
  let F := f high
  let G := g high
  let R := rho high
  let A := quarter*sq F - F*G - quarter*sq G - eta high
  let S := weight high (one-c+b)
  let v := one-b-c
  let P := weight high (if flipP then -v else v)
  let r := trig (h*t)
  let C := half*(S-P)
  let q := sq r
  let proj := if flipT then -t else t
  let X := delta b
  let Y := delta c
  let E := b*c+half*G*(X+Y)+half*(F-G)*(b*Y+c*X)+A*X*Y
  (one-q)*E + q*(half+half*(S+P)-half*F*(X+Y))
    + (one-G)*ell b*ell c*(proj-q) + (if flipOdd then -C else C)*((one-R)*r+R*t)

def slack (high : Bool) (i : Nat) (pos : Bool) (ch : Ch) :=
  let ⟨a,b,c,p,q,H,s,f,g⟩ := ch
  let t₀ := -slope g (s*H) (p*q)
  let t₁ := slope g (p*H) (s*q)
  let t₂ := slope (f*g) (q*H) (s*p)
  a+b+c -
    pivot high b c t₀ (i >= 4) false (!pos) -
    pivot high a c t₁ (i >= 5) (i == 3) false -
    pivot high a b t₂ (i >= 6) (i == 3) false

def accept (high : Bool) (i : Nat) (pos : Bool) (depth path : Nat) :=
  let b := decode i path depth
  let ch := chart i (coord b.x 21) (coord b.y 22) (coord b.z 26)
  depth ≤ 45 &&
    ((i == 6 && pos && check (ch.p*ch.q-ch.s*ch.H*sq ch.g)) ||
      passes i pos (face b.x) (face b.y) (face b.z) (slack high i pos ch))

inductive Cover (high : Bool) (i : Nat) (pos : Bool) : Nat → Nat → Prop where
  | leaf {d p} : accept high i pos d p = true → Cover high i pos d p
  | split {d p} : Cover high i pos (d+1) p → Cover high i pos (d+1) (p + (1 <<< d)) →
      Cover high i pos d p

end Trial.AllMeasures
