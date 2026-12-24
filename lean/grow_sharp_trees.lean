import AngleSum.Sharp.Trial

/-! Finds the subdivision trees in sharp_trees.txt. Nothing here is trusted: a box counts as closed only
when `accept`, the test the kernel runs again, accepts it.

    lean --run grow_sharp_trees.lean CHART SIGN     (SIGN 0 or 1)

prints the tree in preorder: 0 closes the box, j+1 halves coordinate j. -/
open Trial Trial.Sharp

/-- The coordinate that costs the lower bound most, else the widest. -/
def choose (i : Nat) (pos : Bool) (b : Box) : Nat := Id.run do
  let v := Trial.Sharp.slack i pos (chart i (coord b.x 21) (coord b.y 22) (coord b.z 26))
  let X := face b.x; let Y := face b.y; let Z := face b.z
  let a := (X == 1).toNat
  let perp := (i < 2 && Y == 1) || (i == 3 && Y == 2)
  let b' := (perp || (i >= 2 && Y == 1 && !pos)).toNat
  let c := (i == 6 && Z == 1).toNat
  let mask := if X == 2 && perp then (if pos || i == 3 then 3 else if Z == 1 then 7 else 0)
    else if X == 1 then
      if i < 2 && Z == 2 then 5 else if i == 4 && Y == 2 then 3
      else if (i == 5 && Y == 2 && Z == 1) || (i == 6 && Y == 1 && Z == 2 && !pos) then 7 else 0
    else 0
  let mut pull := #[0,0,0]
  for k in [0:4] do
    if (if mask == 0 then k == 0 else k > 0 && (mask >>> (k-1)) % 2 == 1) then
      if margin v.p X Y Z a b' c mask k ≤ (v.e : Int) then
        for (l,m,n) in monomials do
          if l < a || m < b' || n < c then continue
          let x := l-a; let y := m-b'; let z := n-c
          let g := if mask == 0 then 0 else if x != 0 && mask % 2 == 1 then 1
            else if y != 0 && (mask/2) % 2 == 1 then 2 else if z != 0 && mask/4 == 1 then 3 else 0
          if g != k then continue
          let w := coeff v.p (21*l+22*m+26*n)
          let u := if oddTerm X x || oddTerm Y y || oddTerm Z z then -(w.natAbs : Int) else w
          let x := if g == 1 then x-1 else x
          let y := if g == 2 then y-1 else y
          let z := if g == 3 then z-1 else z
          if u < 0 then
            if x > 0 then pull := pull.modify 0 (· + u.natAbs)
            if y > 0 then pull := pull.modify 1 (· + u.natAbs)
            if z > 0 then pull := pull.modify 2 (· + u.natAbs)
  let pick (p : Array Nat) := if p[0]! ≥ p[1]! && p[0]! ≥ p[2]! then 0 else if p[1]! ≥ p[2]! then 1 else 2
  if v.ok && pull[0]!+pull[1]!+pull[2]! > v.e then pick pull
  else pick #[b.x.hi-b.x.lo, b.y.hi-b.y.lo, b.z.hi-b.z.lo]

partial def grow (i : Nat) (pos : Bool) (d : Nat) (b : Box) : IO Unit := do
  if d > 45 then throw (IO.userError s!"depth at {repr b}")
  if d ≥ 5 && accept i pos d b then IO.print "0" else
    let j := if d < 5 then d % 3 else choose i pos b
    IO.print (j+1)
    grow i pos (d+1) (cut b j false)
    grow i pos (d+1) (cut b j true)

def main (args : List String) : IO Unit := do
  let i := args[0]!.toNat!
  grow i (args[1]! == "1") 0 (start i)
  IO.println ""
