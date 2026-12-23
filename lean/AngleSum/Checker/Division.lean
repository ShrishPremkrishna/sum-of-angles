import AngleSum.Checker.Variables
import Mathlib.Tactic.FieldSimp

namespace Enclosure
open Trial

theorem floorDiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (↑(a / (b : ℤ)) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ↑(a / (b : ℤ)) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hbr, div_lt_iff₀ hbr]
  have h := Int.emod_add_mul_ediv a b
  have hl := Int.emod_nonneg a hbz.ne'
  have hu := Int.emod_lt_of_pos a hbz
  have hw : a / b * b ≤ a ∧ a < (a / b + 1) * b := by
    rw [add_mul, one_mul, mul_comm _ (b : ℤ)]
    omega
  exact_mod_cast hw

theorem approxDiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    |(a : ℝ) / b - ↑(a / (b : ℤ))| ≤ 1 := by
  have h := floorDiv a hb
  rw [abs_le]
  constructor <;> linarith

theorem floorNat (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b < ↑(a / b) + 1 := by
  simpa [← Int.natCast_ediv] using floorDiv a hb

theorem rat_model (a : ℤ) {b : ℕ} (hb : 0 < b) :
    Models (rat a b) (const ((a : ℝ)/b)) := by
  apply scalar_model
  rw [Nat.cast_one, ← mul_div_assoc, mul_comm]
  have e := approxDiv (a*F) hb
  rw [Int.cast_mul, Int.cast_natCast] at e
  exact e

theorem one_model : Models one (const 1) := by
  apply scalar_model
  simp

end Enclosure
