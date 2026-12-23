import AngleSum.Checker.Truncation

namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

theorem low_inactive {a b : Word} (ha : Tight a) (hb : Tight b)
    {k : ℕ} (hk : k < 105) (h : active k = false) :
    conv (Trial.val a) (Trial.val b) k = 0 := by
  unfold conv
  simp only [sumZ_sum]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hi hj
  split
  · rename_i he
    subst k
    cases ai : active i with
    | false => rw [val_inactive ha hi ai, zero_mul]
    | true =>
      cases aj : active j with
      | false => rw [val_inactive hb hj aj, mul_zero]
      | true => exact absurd (exponent_sum hi hj ai aj hk).1 (by simp [h])
  · rfl

theorem rounding_bound {a b : Word} (ha : Tight a) (hb : Tight b) :
    Bound (low a b - (F : ℝ) • decodePoly (times a b)) (35 * (↑(F/2 : ℕ) : ℝ)) := by
  have e : mass 105 (repeatAt (F/2)) = 35 * (F/2) := by decide +kernel
  have e' : (35 * (↑(F/2 : ℕ) : ℝ)) = ∑ i ∈ lanes, (repeatAt (F/2) i : ℝ) := by
    rw [mass_sum] at e
    rw [lanes, ← Nat.cast_sum, e, Nat.cast_mul, Nat.cast_ofNat]
  rw [e']
  unfold low decodePoly
  rw [Finset.smul_sum, ← sum_sub_distrib]
  apply Bound.sum
  intro i hi
  rw [show i ∈ lanes ↔ i < 105 from mem_range] at hi
  rw [smul_smul, ← sub_smul]
  apply ((monoAt_bound i).atom _).mono
  cases act : active i with
  | false =>
    have he : Trial.val (times a b) i = 0 := by
      simp [Trial.val, times, rounded, repeatAt, act]
    simp [he, low_inactive ha hb hi act, repeatAt, act]
  | true =>
    have h := Nat.cast_le (α := ℝ) |>.mpr (mul_round ha hb hi act)
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
    simp only [repeatAt, act, ite_true]
    rw [abs_sub_comm]
    exact h

theorem poly_product {a b : Word} (ha : Tight a) (hb : Tight b) :
    Bound (decodePoly a * decodePoly b - (F : ℝ) • decodePoly (times a b))
      (↑(tailMass a b) + 35 * (↑(F/2 : ℕ) : ℝ)) := by
  have h := (truncate_bound ha hb).add (rounding_bound ha hb)
  rwa [sub_add_sub_cancel] at h

end
end Enclosure
