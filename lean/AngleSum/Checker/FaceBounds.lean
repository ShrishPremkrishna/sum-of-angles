import AngleSum.Checker.FaceGroups

namespace Enclosure.FaceData
open Trial
noncomputable section
variable {d : FaceData} {p : Pt} {i j k g : ℕ}

theorem term_add (d : FaceData) (p : Pt) (i j k : ℕ) (t : ℝ) :
    d.term p (d.a+i) (d.b+j) (d.c+k) t =
      mon d.a d.b d.c p * (mon i j k p * d.scale i j k t) := by
  simp [term, mon, pow_add]
  ring

def cost (d : FaceData) (p : Pt) := mon d.a d.b d.c p * d.groups p (fun _ => 1)

theorem cost_nonneg (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) : 0 ≤ d.cost p := by
  have h := groups_mono hd hp (f := fun _ => 0) (g := fun _ => 1) (fun _ => zero_le_one)
  exact mul_nonneg (base_nonneg hd hp) (by simpa [groups] using h)

theorem control (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) : Controls (d.test p hp t ht ht') (d.cost p) := by
  intro i j k
  rw [test_mon hd hp]
  by_cases e : i < d.a ∨ j < d.b ∨ k < d.c
  · rw [term, ite_eq_left e, abs_zero]
    exact cost_nonneg hd hp
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.a ≤ i)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.b ≤ j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.c ≤ k)
  rw [term_add]
  rcases assign i j k hd with ⟨h,h',_⟩ | ⟨ha,_⟩
  · simp only [scale, ite_eq_right h, h', pow_zero, sub_self, mul_zero, abs_zero]
    exact cost_nonneg hd hp
  have hs : |d.scale i j k t| ≤ 1 := by
    unfold scale
    split
    · simp
    · rw [abs_le]
      constructor <;> linarith [(show t^d.degree i j k ≤ 1 from pow_le_one₀ ht.le ht'), pow_nonneg ht.le (d.degree i j k)]
  have hw := groups_mono hd hp (f := fun n => if d.group i j k = n then 1 else 0)
    (g := fun _ => 1) (by intro n; split <;> norm_num)
  rw [ha.single, mul_one] at hw
  rw [abs_mul, abs_of_nonneg (base_nonneg hd hp), abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hs).trans
    ((ha.bound hd hp).trans hw)) (base_nonneg hd hp)

def signed (d : FaceData) (i j k g : ℕ) (v : ℤ) : ℤ :=
  let u := if d.odd i j k then -(v.natAbs : ℤ) else v
  if i+j+k == (if g == 0 then 0 else 1) || u < 0 then u else 0

theorem signed_bound (hd : d.Valid) (hp : Inward d.X d.Y d.Z p)
    (ha : Assigned d i j k g) (v : ℤ) :
    factor p g * d.signed i j k g v ≤ (v:ℝ) * mon i j k p := by
  have hb := ha.bound hd hp
  have hf := (abs_nonneg _).trans hb
  unfold signed
  cases he : d.odd i j k
  · have hm := mon_nonneg hp he
    generalize hn : (if g == 0 then 0 else 1 : ℕ) = n at *
    simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    split
    next h =>
      rcases h with h|h
      · rw [ha.leading p (h.trans hn.symm), mul_comm]
      · rw [mul_comm]
        exact mul_le_mul_of_nonpos_left ((le_abs_self _).trans hb) (by exact_mod_cast h.le)
    next h =>
      rw [Int.cast_zero, mul_zero]
      exact mul_nonneg (by exact_mod_cast (by omega : 0 ≤ v)) hm
  · have h : factor p g * (-|(v:ℝ)|) ≤ (v:ℝ)*mon i j k p := by
      rw [mul_neg, mul_comm]
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hb (abs_nonneg (v:ℝ)))).trans
        (by rw [← abs_mul]; exact neg_abs_le _)
    by_cases hv : v = 0
    · simp [hv]
    have hn : -(v.natAbs : ℤ) < 0 := by omega
    simp only [ite_true, hn, decide_true, Bool.or_true, Int.cast_neg, Int.cast_natCast]
    simpa using h

def contribution (d : FaceData) (i j k : ℕ) (v : ℤ) (n : ℕ) : ℤ :=
  if i < d.a || j < d.b || k < d.c then 0 else
  let x := i-d.a
  let y := j-d.b
  let z := k-d.c
  let g := d.group x y z
  if g != n then 0 else d.signed x y z g v

theorem per_term (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (i j k : ℕ) (v : ℤ) :
    mon d.a d.b d.c p * d.groups p (fun n => (d.contribution i j k v n:ℝ)) ≤
      (v:ℝ) * d.term p i j k 0 := by
  by_cases e : i < d.a ∨ j < d.b ∨ k < d.c
  · simp [contribution,term,or_assoc,e,groups]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.a ≤ i)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.b ≤ j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d.c ≤ k)
  rw [term_add]
  have he (n : ℕ) : (d.contribution (d.a+i) (d.b+j) (d.c+k) v n:ℝ) =
      if d.group i j k = n then (d.signed i j k (d.group i j k) v:ℝ) else 0 := by
    simp [contribution,ite_not]
  simp_rw [he]
  rcases assign i j k hd with ⟨h,h',h₀⟩ | ⟨ha,hm⟩
  · simp [scale,h,h',h₀,groups]
  have hs : d.scale i j k 0 = 1 := by
    rcases hm with h|h <;> simp [scale,h]
  rw [ha.single, hs, mul_one, mul_left_comm (v:ℝ)]
  exact mul_le_mul_of_nonneg_left (signed_bound hd hp ha v) (base_nonneg hd hp)

end
end Enclosure.FaceData
