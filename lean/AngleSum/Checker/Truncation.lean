import AngleSum.Checker.Monomials

namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

def low (a b : Word) : Fn :=
  ∑ k ∈ lanes, (conv (Trial.val a) (Trial.val b) k : ℝ) • monoAt k

def pair (a b : Word) (i j : ℕ) : ℝ :=
  (Trial.val a i : ℝ) * (Trial.val b j : ℝ)

theorem low_eq (a b : Word) :
    low a b = ∑ i ∈ lanes, ∑ j ∈ lanes,
      if i+j < 105 then pair a b i j • monoAt (i+j) else 0 := by
  unfold low lanes conv
  simp only [sumZ_sum, Int.cast_sum, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [apply_ite (Int.cast (R := ℝ)), Int.cast_zero, Int.cast_mul,
    ite_smul, zero_smul, sum_ite_eq', mem_range, pair]

theorem tail_eq (a b : Word) :
    (tailMass a b : ℝ) = ∑ i ∈ lanes, ∑ j ∈ lanes,
      if i+j < 105 then (0 : ℝ) else |pair a b i j| := by
  have e (k : ℕ) : (absConv a b k : ℝ) =
      (conv (magZ a) (magZ b) k : ℝ) := by
    rw [← absConv_cast, Int.cast_natCast]
  unfold tailMass lanes
  rw [mass_sum, Nat.cast_sum]
  simp only [e, conv, sumZ_sum, Int.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  by_cases h : i+j < 105
  · rw [ite_eq_left h]
    apply sum_eq_zero
    intro k _
    rw [ite_eq_right (by omega : 105 + k ≠ i + j), Int.cast_zero]
  · rw [ite_eq_right h, sum_eq_single_of_mem (i+j-105) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega : 105+(i+j-105) = i+j)]
      simp only [magZ, Int.cast_mul, Int.cast_natCast, mag_cast, pair, abs_mul]
    · intro k _ hk
      rw [ite_eq_right (by omega : 105 + k ≠ i+j), Int.cast_zero]

theorem truncate_bound {a b : Word} (ha : Tight a) (hb : Tight b) :
    Bound (decodePoly a * decodePoly b - low a b) (tailMass a b : ℝ) := by
  rw [low_eq, tail_eq]
  unfold decodePoly
  rw [sum_mul, ← sum_sub_distrib]
  apply Bound.sum
  intro i hi
  rw [mul_sum, ← sum_sub_distrib]
  apply Bound.sum
  intro j hj
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  change Bound (pair a b i j • (monoAt i * monoAt j) - _) _
  split
  · rename_i hk
    rw [show i ∈ lanes ↔ i < 105 from mem_range] at hi
    rw [show j ∈ lanes ↔ j < 105 from mem_range] at hj
    have he : pair a b i j • (monoAt i * monoAt j) = pair a b i j • monoAt (i+j) := by
      cases h : active i with
      | false => simp [pair, val_inactive ha hi h]
      | true =>
        cases g : active j with
        | false => simp [pair, val_inactive hb hj g]
        | true => rw [monoAt_mul hi hj h g hk]
    rw [he, sub_self]
    exact zero
  · rw [sub_zero]
    have hn := (monoAt_bound i).mul (monoAt_bound j)
    rw [mul_one] at hn
    exact hn.atom _

end
end Enclosure
