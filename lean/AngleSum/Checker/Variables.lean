import AngleSum.Checker.Radius

namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

def deltaAt (j r i : ℕ) := if i = j then r else 0

theorem deltaAt_pack (j r : ℕ) (hj : j < 105) :
    pack W 105 (deltaAt j r) = r * bit j := by
  apply Int.ofNat_inj.mp
  rw [← evalZ_pack, evalZ, sumZ_sum]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [deltaAt, ite_eq_left rfl, Int.natCast_mul]
    have h : bit j = R^j := by
      simp [bit, R, Nat.shiftLeft_eq, Nat.pow_mul]
    rw [h, Int.natCast_pow]
  · intro i _ hi
    simp [deltaAt, hi]

def startWord (m r j i : ℕ) := repeatAt B i + deltaAt 0 m i + deltaAt j r i

theorem arg_encodes {m r j : ℕ} (hm : m ≤ F) (hr : r ≤ F)
    (hj : j < 105) (act : active j = true) (h : (arg m r j).ok = true) :
    Encodes (arg m r j) (startWord m r j) := by
  refine encodes_mk h ?_ ?_ ?_
  · unfold startWord
    rw [pack_add, pack_add, deltaAt_pack j r hj, deltaAt_pack 0 m (by decide),
      ← bias_eq, show bit 0 = 1 by decide, mul_one]
  · intro i _ hi
    have h0 : i ≠ 0 := by rintro rfl; exact (by decide : active 0 ≠ false) hi
    have h1 : i ≠ j := by rintro rfl; simp [hi] at act
    simp [startWord, repeatAt, deltaAt, hi, h0, h1]
  · intro i _
    have : 2*F < B := by decide
    unfold startWord repeatAt deltaAt
    split_ifs <;> omega

theorem decode_start {m r j : ℕ} (hj : j < 105) :
    decodePoly (startWord m r j) = const ↑m + (r : ℝ) • monoAt j := by
  have v (i : ℕ) : (Trial.val (startWord m r j) i : ℝ) =
      (if i = 0 then (m : ℝ) else 0) + if i = j then (r : ℝ) else 0 := by
    simp only [Trial.val, startWord, deltaAt, Int.cast_sub, Int.cast_natCast, Nat.cast_add,
      Nat.cast_ite, Nat.cast_zero, Int.cast_add, Int.cast_zero, apply_ite (Int.cast (R := ℝ))]
    ring
  unfold decodePoly
  simp only [v, add_smul, sum_add_distrib, ite_smul, zero_smul, lanes,
    sum_ite_eq', mem_range, hj, ite_true, Nat.zero_lt_succ]
  ext p
  simp [const, monoAt, xDeg, yDeg, zDeg, mon]

theorem arg_model {m r j : ℕ} (hm : m ≤ F) (hr : r ≤ F)
    (hj : j < 105) (act : active j = true) :
    Models (arg m r j) (const ((m : ℝ)/F) + ((r : ℝ)/F) • monoAt j) := by
  intro h
  refine ⟨_, arg_encodes hm hr hj act h, ?_⟩
  rw [decode_start hj, smul_add, smul_smul, mul_div_cancel₀ _ Fpos.ne']
  have e : (F : ℝ) • const ((m : ℝ)/F) = const ↑m := by
    ext
    exact mul_div_cancel₀ _ Fpos.ne'
  rw [e, sub_self]
  change Bound 0 ((0 : ℕ) : ℝ)
  rw [Nat.cast_zero]
  exact zero

end
end Enclosure
