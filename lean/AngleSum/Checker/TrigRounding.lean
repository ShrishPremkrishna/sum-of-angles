import AngleSum.Checker.TrigSeries

namespace Enclosure
open Real Trial Finset
noncomputable section

def scDigit (s : ℕ) (b : Bool) : ℤ :=
  if s % 2 == (if b then 0 else 1) then
    (if s % 4 ≥ 2 then -(B : ℤ) else (B : ℤ)) /
      (if b then ((s+1 : ℕ) : ℤ) else 1)
  else 0

theorem scDigit_bound (s : ℕ) (b : Bool) :
    |(B:ℝ) * scD b s 0 - scDigit s b| ≤ 1 := by
  rw [scOrigin, scDigit]
  by_cases H : (s % 2 == (if b then 0 else 1)) = true <;> simp only [H, ite_true]
  · let a : ℤ := if s % 4 ≥ 2 then -(B : ℤ) else B
    have he : (B:ℝ) * (if s % 4 ≥ 2 then (-1:ℝ) else 1) = a := by
      unfold a
      split <;> simp
    rw [← mul_div_assoc, he]
    cases b
    · simp [a]
    · simpa using approxDiv a (Nat.succ_pos s)
  · simp

theorem scStep (m : ℤ) (j k : ℕ) (b : Bool) :
    let i := 36-k
    |(B:ℝ) * scD b (i+j) 0 + (m/F:ℝ) * scAux m j b k / (i+1:ℝ) -
      scAux m j b (k+1)| ≤ 2 := by
  let i := 36-k
  have he := approxDiv (m * scAux m j b k)
    (Nat.mul_pos (show 0 < F by decide) (Nat.succ_pos i))
  rw [Int.cast_mul, Nat.cast_mul, Nat.cast_succ, ← div_div] at he
  change |(B:ℝ) * scD b (i+j) 0 + (m/F:ℝ) * scAux m j b k / (i+1:ℝ) -
    ↑(scDigit (i+j) b + m * scAux m j b k / ↑(F*(i+1) : ℕ))| ≤ 2
  rw [Int.cast_add, add_sub_add_comm, div_mul_eq_mul_div]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (scDigit_bound (i+j) b) he).trans (by norm_num)

theorem scPower {x : ℝ} (hx : |x| ≤ 3) (n : ℕ) :
    |x^n / n.factorial| ≤ 5 := by
  rw [abs_div, abs_pow, Nat.abs_cast, div_le_iff₀ (by positivity)]
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) hx n) ?_
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    by_cases hn : n < 2
    · interval_cases n <;> norm_num [Nat.factorial]
    have h : (3:ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ n+1)
    rw [mul_left_comm (5:ℝ), mul_comm]
    gcongr

def scPrefix (b : Bool) (j : ℕ) (x : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, coef (fun k => scD b (k+j)) 0 i * x^i

theorem scTruncate (b : Bool) (j : ℕ) {x : ℝ} (hx : |x| ≤ 3) :
    |(B:ℝ) * (scD b j x - scPrefix b j x 37)| ≤ 1000000 := by
  have hd : Family (fun k => scD b (k+j)) := by
    intro n y
    simp only [Nat.succ_add]
    exact scFamily b (n+j) y
  obtain ⟨y, hy⟩ := hd.remainder 0 x 36
  rw [zero_add, zero_add] at hy
  change scD b j x - scPrefix b j x 37 = _ at hy
  rw [hy, coef, abs_mul, abs_mul, abs_pow, abs_div, Nat.abs_cast, Nat.abs_cast]
  calc
    _ ≤ (B:ℝ) * (1 / (37).factorial * 3^37) := by
      gcongr
      exact scBound _ _ _
    _ ≤ _ := by norm_num [show B = 79228162514264337593543950336 by decide, Nat.factorial]

theorem scError (m : ℤ) (j : ℕ) (b : Bool) (hx : |(m:ℝ)/F| ≤ 3)
    (k : ℕ) (hk : k ≤ 37) :
    let x := (m:ℝ)/F
    let i := 37-k
    |(B:ℝ) * (scD b j x - scPrefix b j x i) - x^i/i.factorial * scAux m j b k| ≤
      1000000 + 10*(k:ℝ) := by
  let x := (m:ℝ)/F
  induction k with
  | zero => simpa [scAux] using scTruncate b j hx
  | succ k ih =>
    let i := 36-k
    have hprev := ih (by omega)
    rw [show 37-k = i+1 by unfold i; omega] at hprev
    have eq : scPrefix b j x (i+1) = scPrefix b j x i +
        scD b (i+j) 0 / i.factorial * x^i := by rw [scPrefix, sum_range_succ]; rfl
    dsimp only at hprev
    rw [eq, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hprev
    have localErr := abs_mul (x^i/i.factorial) ((B:ℝ) * scD b (i+j) 0 +
      x * scAux m j b k / (i+1:ℝ) - scAux m j b (k+1))
    have he := localErr.le.trans (mul_le_mul (scPower hx i) (scStep m j k b)
      (abs_nonneg _) (by norm_num))
    rw [show 37-(k+1) = i by unfold i; omega]
    change |(B:ℝ)*(scD b j x - scPrefix b j x i) - x^i/i.factorial * scAux m j b (k+1)| ≤ _
    have h := (abs_add_le _ _).trans (add_le_add hprev he)
    rw [Nat.cast_succ]
    convert h using 1
    · congr 1
      unfold x
      rw [← div_div]
      ring
    · ring

theorem fact_eq (j : ℕ) : fact j = j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fact, ih, Nat.factorial_succ]

def scEntry (m : ℤ) (b : Bool) (j : ℕ) :=
  scalar (scAux m j b 37 / ((fact j * (1 <<< 32) : ℕ) : ℤ)) 2

theorem scEntry_model (m : ℤ) (b : Bool) (j : ℕ) (hx : |(m:ℝ)/F| ≤ 3) :
    Models (scEntry m b j) (const (coef (scD b) ((m:ℝ)/F) j)) := by
  have h := scError m j b hx 37 le_rfl
  norm_num [scPrefix, show B = 79228162514264337593543950336 by decide] at h
  unfold scEntry
  rw [fact_eq, show (1 <<< 32:ℕ) = 4294967296 by decide]
  apply scalar_model
  let a := scAux m j b 37
  have ha := approxDiv a (Nat.mul_pos (Nat.factorial_pos j) (by decide : 0 < 4294967296))
  rw [Nat.cast_mul, Nat.cast_ofNat] at ha
  rw [Nat.cast_ofNat]
  refine (abs_sub_le _ ((a:ℝ) / (j.factorial * 4294967296:ℝ)) _).trans
    ((add_le_add ?_ ha).trans (by norm_num : (1:ℝ)+1 ≤ 2))
  rw [coef, show (F:ℝ) = 18446744073709551616 by exact_mod_cast (show F = _ by decide),
    ← mul_div_assoc, div_mul_eq_div_div, div_right_comm, ← sub_div, abs_div, Nat.abs_cast,
    div_le_iff₀ (by positivity), one_mul]
  have hj : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold a
  rw [show (F:ℝ) = 18446744073709551616 by exact_mod_cast (show F = _ by decide)] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

end
end Enclosure
