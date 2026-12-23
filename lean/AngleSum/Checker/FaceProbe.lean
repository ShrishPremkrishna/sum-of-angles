import AngleSum.Checker.FaceGeometry

namespace Enclosure
open Trial Filter Topology
noncomputable section

def Probe.diff (L M : Probe) (a : ℝ) : Probe where
  L := L.L - a • M.L
  seq := fun h => (L.seq h).sub (tendsto_const_nhds.mul (M.seq h))

namespace FaceData
variable {d : FaceData} {p : Pt} {v : Fn}

def flag (a : ℕ) : ℝ := if a = 1 then 1 else 0

def pickX (d : FaceData) (p : Pt) (hp : Inward d.X d.Y d.Z p) : Probe :=
  (point p hp.1).diff (point (0,p.2) ⟨by simp,hp.1.2⟩) (flag d.a)

def pickY (d : FaceData) (p : Pt) (hp : Inward d.X d.Y d.Z p) : Probe :=
  (d.pickX p hp).diff (d.pickX (p.1,0,p.2.2)
    ⟨⟨hp.1.1,by simp,hp.1.2.2⟩,hp.2.1,fun _ => le_rfl,hp.2.2.2⟩) (flag d.b)

def pick (d : FaceData) (p : Pt) (hp : Inward d.X d.Y d.Z p) : Probe :=
  (d.pickY p hp).diff (d.pickY (p.1,p.2.1,0)
    ⟨⟨hp.1.1,hp.1.2.1,by simp⟩,hp.2.1,hp.2.2.1,fun _ => le_rfl⟩) (flag d.c)

theorem pick_eval (hp : Inward d.X d.Y d.Z p) (hv : d.Zeros v) :
    (d.pick p hp).L v = v p := by
  have hx {q : Pt} (hq : Inward d.X d.Y d.Z q) :
      (d.pickX q hq).L v = v q := by
    change v q - flag d.a * v (0,q.2) = v q
    by_cases e : d.a = 1
    · rw [hv.x (0,q.2) ⟨⟨by simp,hq.1.2⟩,fun _ => le_rfl,hq.2.2⟩ e rfl]
      ring
    · simp [flag,e]
  have hy {q : Pt} (hq : Inward d.X d.Y d.Z q) :
      (d.pickY q hq).L v = v q := by
    simp only [pickY, Probe.diff, LinearMap.sub_apply, LinearMap.smul_apply, hx, smul_eq_mul]
    erw [hx]
    by_cases e : d.b = 1
    · rw [hv.y (q.1,0,q.2.2) ⟨⟨hq.1.1,by simp,hq.1.2.2⟩,hq.2.1,fun _ => le_rfl,hq.2.2.2⟩ e rfl]
      ring
    · simp [flag,e]
  simp only [pick, Probe.diff, LinearMap.sub_apply, LinearMap.smul_apply, hy, smul_eq_mul]
  erw [hy]
  by_cases e : d.c = 1
  · rw [hv.z (p.1,p.2.1,0) ⟨⟨hp.1.1,hp.1.2.1,by simp⟩,hp.2.1,hp.2.2.1,fun _ => le_rfl⟩ e rfl]
    ring
  · simp [flag,e]

theorem flag_pow {a : ℕ} (ha : a ≤ 1) (x : ℝ) (i : ℕ) :
    x^i - flag a * 0^i = if i < a then 0 else x^i := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl|rfl <;> cases i <;> simp [flag]

theorem pick_mon (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (i j k : ℕ) :
    (d.pick p hp).L (mon i j k) =
      if i < d.a ∨ j < d.b ∨ k < d.c then 0 else mon i j k p := by
  have e : (d.pick p hp).L (mon i j k) =
      (p.1^i - flag d.a * 0^i)*(p.2.1^j - flag d.b * 0^j)*(p.2.2^k - flag d.c * 0^k) := by
    simp only [pick, pickY, pickX, Probe.diff, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, point, LinearMap.coe_mk, AddHom.coe_mk, mon]
    ring
  rw [e, flag_pow hd.a, flag_pow hd.b, flag_pow hd.c]
  by_cases h : i < d.a <;> by_cases h' : j < d.b <;> by_cases h'' : k < d.c <;>
    simp [h,h',h'',mon]

def sample (d : FaceData) (p : Pt) (v : Fn) (t : ℝ) : ℝ :=
  if d.mask = 0 then v p else v p - v (d.ray p t) / t^(d.degree d.a d.b d.c)

theorem sample_limit (hp : Inward d.X d.Y d.Z p) (hv : d.Zeros v) :
    Tendsto (d.sample p v) (𝓝[>] 0) (𝓝 (v p)) := by
  by_cases e : d.mask = 0
  · unfold sample
    simp [e]
  · unfold sample
    simpa [e] using
      (tendsto_const_nhds (x := v p)).sub (hv.limit e p hp)

def test (d : FaceData) (p : Pt) (hp : Inward d.X d.Y d.Z p)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : Probe :=
  if d.mask = 0 then d.pick p hp else
  (d.pick p hp).diff (d.pick (d.ray p t) (inward_ray hp ht.le ht'))
    ((t^(d.degree d.a d.b d.c))⁻¹)

variable {t : ℝ}

theorem test_eval (hp : Inward d.X d.Y d.Z p) (hv : d.Zeros v)
    (ht : 0 < t) (ht' : t ≤ 1) :
    (d.test p hp t ht ht').L v = d.sample p v t := by
  unfold test sample
  split
  · exact pick_eval hp hv
  · simp only [Probe.diff, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pick_eval hp hv, pick_eval (inward_ray hp ht.le ht') hv, div_eq_inv_mul]

def scale (d : FaceData) (i j k : ℕ) (t : ℝ) :=
  if d.mask = 0 then 1 else 1 - t^(d.degree i j k)

def term (d : FaceData) (p : Pt) (i j k : ℕ) (t : ℝ) :=
  if i < d.a ∨ j < d.b ∨ k < d.c then 0
  else mon i j k p * d.scale (i-d.a) (j-d.b) (k-d.c) t

theorem test_mon (hd : d.Valid) (hp : Inward d.X d.Y d.Z p)
    (ht : 0 < t) (ht' : t ≤ 1) (i j k : ℕ) :
    (d.test p hp t ht ht').L (mon i j k) = d.term p i j k t := by
  unfold test term scale
  split
  · simp [pick_mon hd hp, *]
  · simp only [Probe.diff, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pick_mon hd hp, pick_mon hd (inward_ray hp ht.le ht')]
    split
    · ring
    next h =>
      have e := d.degree_add (i-d.a) (j-d.b) (k-d.c)
      rw [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega),
        Nat.add_sub_of_le (by omega)] at e
      rw [ray_mon, e, pow_add, mul_assoc (t^_), inv_mul_cancel_left₀ (by positivity)]
      ring

end FaceData
end
end Enclosure
