import AngleSum.Checker.FaceProbe

namespace Enclosure.FaceData
open Trial
noncomputable section

def group (d : FaceData) (i j k : ℕ) : ℕ :=
  if d.mask == 0 then 0 else if i != 0 && Nat.land d.mask 1 != 0 then 1
  else if j != 0 && Nat.land d.mask 2 != 0 then 2
  else if k != 0 && Nat.land d.mask 4 != 0 then 3 else 0

def groups (d : FaceData) (p : Pt) (f : ℕ → ℝ) :=
  if d.mask = 0 then f 0 else
    p.1*f 1 + (if d.mask = 5 then 0 else p.2.1*f 2) +
      (if d.mask = 3 then 0 else p.2.2*f 3)

def factor (p : Pt) (g : ℕ) : ℝ :=
  if g = 1 then p.1 else if g = 2 then p.2.1 else if g = 3 then p.2.2 else 1

variable {d : FaceData} {p : Pt} {i j k g : ℕ}

inductive Assigned (d : FaceData) (i j k : ℕ) : ℕ → Prop where
  | plain (h : d.mask = 0) : Assigned d i j k 0
  | x (h : d.mask ≠ 0) (hi : i ≠ 0) : Assigned d i j k 1
  | y (h : d.mask ≠ 0) (h' : d.mask ≠ 5) (hj : j ≠ 0) : Assigned d i j k 2
  | z (h : d.mask ≠ 0) (h' : d.mask ≠ 3) (hk : k ≠ 0) : Assigned d i j k 3

theorem assign (i j k : ℕ) (hd : d.Valid) :
    (d.mask ≠ 0 ∧ d.degree i j k = 0 ∧ d.group i j k = 0) ∨
      (Assigned d i j k (d.group i j k) ∧ (d.mask = 0 ∨ d.degree i j k ≠ 0)) := by
  rcases hd.masks with h|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  all_goals
    simp only [group, degree, h, show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl]
    norm_num
    first | exact .plain h | split_ifs <;> first
      | exact Or.inr ⟨.x (by omega) (by omega), by omega⟩
      | exact Or.inr ⟨.y (by omega) (by omega) (by omega), by omega⟩
      | exact Or.inr ⟨.z (by omega) (by omega) (by omega), by omega⟩
      | omega

theorem groups_mono (hd : d.Valid) (hp : Inward d.X d.Y d.Z p)
    {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) : d.groups p f ≤ d.groups p g := by
  rcases hd.masks with hm|⟨hm,hx,hy⟩|⟨hm,hx,hz⟩|⟨hm,hx,hy,hz⟩
  all_goals
    obtain ⟨_,hX,hY,hZ⟩ := hp
    simp [groups,hm]
    first | exact h 0 | gcongr <;> first | apply h | solve_by_elim

theorem Assigned.single (h : Assigned d i j k g) (p : Pt) (a : ℝ) :
    d.groups p (fun n => if g = n then a else 0) = factor p g * a := by
  cases h <;> simp [groups,factor, *]

theorem base_nonneg (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) :
    0 ≤ mon d.a d.b d.c p := by
  have aux {x : ℝ} {n : ℕ} (hn : n ≤ 1) (hx : n = 1 → 0 ≤ x) : 0 ≤ x^n := by
    rcases (by omega : n = 0 ∨ n = 1) with h|h
    · simp [h]
    · simpa [h] using hx h
  exact mul_nonneg (mul_nonneg (aux hd.a fun h => hp.2.1 (hd.x h))
    (aux hd.b fun h => hp.2.2.1 (hd.y h))) (aux hd.c fun h => hp.2.2.2 (hd.z h))

theorem Assigned.bound (ha : Assigned d i j k g) (hd : d.Valid)
    (hp : Inward d.X d.Y d.Z p) : |mon i j k p| ≤ factor p g := by
  have hn : 0 ≤ factor p g := by
    have h := groups_mono hd hp (f := fun _ => 0)
      (g := fun n => if g = n then 1 else 0) (by intro n; split <;> norm_num)
    rw [ha.single, mul_one] at h
    simpa [groups] using h
  have hm (a b c : ℕ) : |mon a b c p| ≤ 1 := (monomial a b c).pointwise hp.1
  cases ha with
  | plain => simpa [factor] using hm i j k
  | x _ hi =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [show mon (l+1) j k p = factor p 1 * mon l j k p by simp [mon,factor,pow_succ]; ring]
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (hm _ _ _)
  | y _ _ hj =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [show mon i (l+1) k p = factor p 2 * mon i l k p by simp [mon,factor,pow_succ]; ring]
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (hm _ _ _)
  | z _ _ hk =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [show mon i j (l+1) p = factor p 3 * mon i j l p by simp [mon,factor,pow_succ]; ring]
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_of_le_one_right hn (hm _ _ _)

theorem Assigned.leading (ha : Assigned d i j k g) (p : Pt)
    (h : i+j+k = if g == 0 then 0 else 1) : mon i j k p = factor p g := by
  cases ha <;> norm_num at h
  · simp [mon, factor, show i = 0 by omega, show j = 0 by omega, show k = 0 by omega]
  · simp [mon, factor, show i = 1 by omega, show j = 0 by omega, show k = 0 by omega]
  · simp [mon, factor, show i = 0 by omega, show j = 1 by omega, show k = 0 by omega]
  · simp [mon, factor, show i = 0 by omega, show j = 0 by omega, show k = 1 by omega]

def odd (d : FaceData) (i j k : ℕ) :=
  oddTerm d.X i || oddTerm d.Y j || oddTerm d.Z k

theorem mon_nonneg (hp : Inward d.X d.Y d.Z p) (he : d.odd i j k = false) :
    0 ≤ mon i j k p := by
  have aux {X n : ℕ} {x : ℝ} (h : X ≠ 0 → 0 ≤ x) (e : oddTerm X n = false) : 0 ≤ x^n := by
    by_cases hX : X = 0
    · simp [oddTerm,hX] at e
      have ev : Even n := Nat.even_iff.mpr (by omega)
      exact ev.pow_nonneg x
    · exact pow_nonneg (h hX) _
  simp only [odd, Bool.or_eq_false_iff] at he
  exact mul_nonneg (mul_nonneg (aux hp.2.1 he.1.1) (aux hp.2.2.1 he.1.2))
    (aux hp.2.2.2 he.2)

end
end Enclosure.FaceData
