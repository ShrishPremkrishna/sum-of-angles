import AngleSum.Checker.Inputs

namespace Enclosure
open Trial DyadicPack Finset Filter Topology
noncomputable section

def point (p : Pt) (hp : cube p) : Probe where
  L := { toFun := fun v => v p
         map_add' := by intros; rfl
         map_smul' := by intros; rfl }
  seq := fun h => h p hp

theorem point_control (p : Pt) (hp : cube p) : Controls (point p hp) 1 := by
  intro i j k
  change |p.1^i * p.2.1^j * p.2.2^k| ≤ 1
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a*b ≤ 1 := by
    exact (mul_le_of_le_one_left hb ha).trans hb'
  exact aux (aux (pow_le_one₀ (abs_nonneg _) hp.1)
    (by positivity) (pow_le_one₀ (abs_nonneg _) hp.2.1)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hp.2.2)

theorem Bound.pointwise {v : Fn} {b : ℝ} (h : Bound v b) {p : Pt} (hp : cube p) :
    |v p| ≤ b := by
  have hh := h.2 (point p hp) 1 zero_le_one (point_control p hp)
  rw [one_mul] at hh
  exact hh

theorem Bound.divide {u : Fn} {b : ℝ} (h : Bound ((F : ℝ) • u) b) :
    Bound u (b/F) := by
  apply Bound.unscale (div_nonneg h.1 Fpos.le)
  rw [mul_div_cancel₀ _ Fpos.ne']
  exact h

def mid (s : T) : ℝ := (center s : ℝ) / F
def rad (s : T) : ℝ := (radius s : ℝ) / F

theorem radius_word {s : T} {a : Word} (ha : Encodes s a) :
    radius s = mass 105 (magAt (replace a B)) + s.e := by
  have e : magAt (replace a B) 0 = 0 := by
    simp only [magAt, replace, ite_true, show repeatAt B 0 = B from rfl,
      Int.sub_self, Int.natAbs_zero]
  have tail : (fun i => magAt (replace a B) (i+1)) = fun i => magAt a (i+1) := by
    funext i
    simp [magAt, replace]
  rw [mass, e, tail, Nat.zero_add]
  obtain ⟨p,m,k⟩ := s
  have he : p = pack W 105 a := ha.word
  subst p
  exact radius_eq ha.tight

theorem Models.radius {s : T} {v : Fn} (h : Models s v) (ok : s.ok = true) :
    Bound (v - const (mid s)) (rad s) := by
  obtain ⟨a, ha, _⟩ := h ok
  obtain ⟨b, hb, he⟩ := h.recenter ok
  have eq : decodePoly b = decodePoly (replace a B) := by
    apply sum_congr rfl
    intro i hi
    have ee := hb.unique (recenter_encodes ha) i (mem_range.mp hi)
    simp only [Trial.val, ee]
  rw [eq] at he
  have hm := (decode_bound (replace a B)).add he
  rw [add_sub_cancel] at hm
  unfold rad
  rw [radius_word ha, Nat.cast_add]
  exact hm.divide

theorem Models.check {s : T} {v : Fn} (h : Models s v) (hc : Trial.check s = true)
    {p : Pt} (hp : cube p) : 0 < v p := by
  have hh := Bool.and_eq_true_iff.mp hc
  have hlt : (Trial.radius s : ℤ) < center s := of_decide_eq_true hh.2
  have e : rad s < mid s := by
    apply (div_lt_div_iff_of_pos_right Fpos).mpr
    exact_mod_cast hlt
  have hval : |v p - mid s| ≤ rad s := (h.radius hh.1).pointwise hp
  linarith [(abs_le.mp hval).1]

end
end Enclosure
