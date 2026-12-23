import AngleSum.Checker.RootBracket
import Mathlib.Tactic.LinearCombination

namespace Enclosure
open Trial Real
noncomputable section

def twice (inv : Bool) : ℤ := if inv then -1 else 1

def falling (inv : Bool) : ℕ → ℤ
  | 0 => 1
  | j+1 => falling inv j * (twice inv - 2*j)

theorem fact_pos (n : ℕ) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem choose_code (inv : Bool) (j : ℕ) :
    (falling inv j : ℝ) = Ring.choose (alpha inv) j * (2^j * (fact j : ℝ)) := by
  have e : (twice inv : ℝ) = 2*alpha inv := by
    cases inv <;> norm_num [twice,alpha]
  induction j with
  | zero => simp [falling, fact]
  | succ n ih =>
    rw [falling, Int.cast_mul, ih, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, e, fact, Nat.cast_mul, Nat.cast_succ, pow_succ]
    linear_combination -(2 * 2^n * (fact n : ℝ)) * binomial_rec (alpha inv) n

def binEntry (w m : ℕ) (inv : Bool) (j : ℕ) :=
  scalar ((w : ℤ) * falling inv j * ↑(F^j) / ((2^j * fact j * m^j : ℕ) : ℤ))
    (2 + F^j/m^j)

theorem binEntry_model {m w : ℕ} {inv : Bool} (hm : 0 < m)
    (hlo : w*w ≤ radicand m inv) (hhi : radicand m inv < (w+1)^2) (j : ℕ) :
    Models (binEntry w m inv j) (const (rootCoef (alpha inv) ((m : ℝ)/F) j)) := by
  have hf := Fpos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < 2^j * fact j * m^j :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos j) (fact_pos _)) (pow_pos hm _)
  have hf' : 0 < (fact j : ℝ) := Nat.cast_pos.mpr (fact_pos j)
  have ha := approxDiv ((w : ℤ)*falling inv j * ↑(F^j)) hd
  let x := (m : ℝ)/F
  let c := Ring.choose (alpha inv) j
  let r := (F : ℝ)^j / (m : ℝ)^j
  have hr : 0 ≤ r := by unfold r; positivity
  have e : ((↑((w : ℤ)*falling inv j * ↑(F^j)) : ℝ) /
      (↑(2^j * fact j * m^j : ℕ) : ℝ)) = (w : ℝ) * c * r := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, choose_code, Nat.cast_mul,
      Nat.cast_ofNat, c, r]
    field_simp
  rw [e] at ha
  have hbr := bracket hm hlo hhi
  have hdiff : |(F : ℝ) * x^(alpha inv) - w| ≤ 1 := by
    have h₀ : (w : ℝ) ≤ (F : ℝ) * x^(alpha inv) := hbr.1
    have h₁ : (F : ℝ) * x^(alpha inv) ≤ w+1 := hbr.2
    rw [abs_le]; constructor <;> linarith
  have hx : |(F : ℝ) * rootCoef (alpha inv) x j - w*c*r| ≤ r := by
    have he : (F : ℝ) * rootCoef (alpha inv) x j - w*c*r =
        ((F : ℝ) * x^(alpha inv) - w) * c * r := by
      unfold rootCoef c r x
      rw [div_pow]
      field_simp
    rw [he, abs_mul, abs_mul, abs_of_nonneg hr]
    apply mul_le_of_le_one_left hr
    exact (mul_le_of_le_one_left (abs_nonneg _) hdiff).trans (binomial_bound (alpha_bound _) _)
  have hy := (floorNat (F^j) (pow_pos hm j)).2
  rw [Nat.cast_pow, Nat.cast_pow] at hy
  apply scalar_model
  refine (abs_sub_le _ ((w : ℝ) * c * r) _).trans ((add_le_add hx ha).trans ?_)
  rw [Nat.cast_add, Nat.cast_ofNat]
  change r < _ at hy
  linarith

end
end Enclosure
