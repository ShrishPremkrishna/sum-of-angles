import AngleSum.Checker.Radius

/-! Interface to the chart identities. Points are normalized increments.
A nonzero face code means that the increment points inward. -/
namespace Enclosure
open Trial Filter Topology
noncomputable section

structure FaceData where
  X : ℕ
  Y : ℕ
  Z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  mask : ℕ

def faces (i : ℕ) (pos : Bool) (X Y Z : ℕ) : FaceData :=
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
  ⟨X,Y,Z,a,b,c,mask⟩

def Inward (X Y Z : ℕ) (p : Pt) : Prop :=
  cube p ∧ (X ≠ 0 → 0 ≤ p.1) ∧ (Y ≠ 0 → 0 ≤ p.2.1) ∧ (Z ≠ 0 → 0 ≤ p.2.2)

namespace FaceData

def ray (d : FaceData) (p : Pt) (t : ℝ) : Pt :=
  (if d.mask &&& 1 ≠ 0 then t*p.1 else p.1,
   if d.mask &&& 2 ≠ 0 then t*p.2.1 else p.2.1,
   if d.mask &&& 4 ≠ 0 then t*p.2.2 else p.2.2)

def degree (d : FaceData) (i j k : ℕ) :=
  (if d.mask &&& 1 ≠ 0 then i else 0) +
  (if d.mask &&& 2 ≠ 0 then j else 0) +
  (if d.mask &&& 4 ≠ 0 then k else 0)

structure Zeros (d : FaceData) (v : Fn) : Prop where
  x : ∀ p, Inward d.X d.Y d.Z p → d.a = 1 → p.1 = 0 → v p = 0
  y : ∀ p, Inward d.X d.Y d.Z p → d.b = 1 → p.2.1 = 0 → v p = 0
  z : ∀ p, Inward d.X d.Y d.Z p → d.c = 1 → p.2.2 = 0 → v p = 0
  limit : d.mask ≠ 0 → ∀ p, Inward d.X d.Y d.Z p →
    Tendsto (fun t : ℝ => v (d.ray p t) / t^(d.degree d.a d.b d.c)) (𝓝[>] 0) (𝓝 0)

end FaceData

def PassesRule : Prop := ∀ {s : T} {v : Fn} {i X Y Z : ℕ} {pos : Bool} {p : Pt},
  Models s v → passes i pos X Y Z s = true → Inward X Y Z p →
  (faces i pos X Y Z).Zeros v → 0 ≤ v p

end
end Enclosure
