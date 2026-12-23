import AngleSum.Checker.AtanRounding
import AngleSum.Checker.AtanSeries
import AngleSum.Checker.Trig

namespace Enclosure
open Trial Real
noncomputable section

theorem floor_model {a : ℤ} {b : ℕ} {x : ℝ} (hb : 0 < b)
    (he : (F:ℝ)*x = (a:ℝ)/b) : Models (scalar (a/(b:ℤ)) 1) (const x) := by
  apply scalar_model
  rw [he, Nat.cast_one]
  exact approxDiv a hb

def atEntry (m j : ℕ) : T :=
  let d := m*m+F*F
  let c := fun j (s : ℤ) => scalar (s * ↑(F^(j+2)) / ((d^j : ℕ) : ℤ)) 1
  match j with
  | 0 => atan0 m
  | 1 => c 1 1
  | 2 => c 2 (-(m : ℤ))
  | 3 => scalar ((((3*m*m : ℕ) : ℤ)-↑(F*F))*↑(F^5) / ↑(3*d^3 : ℕ)) 1
  | _ => c 4 ((m : ℤ)*(↑(F*F)-↑(m*m)))

theorem atEntry_model {m j : ℕ} (hm : m ≤ 3*F) (hj : j ≤ 4) :
    Models (atEntry m j) (const (coef atD ((m:ℝ)/F) j)) := by
  have hf := Fpos
  have hf' : 0 < F := by decide
  obtain ⟨h₁,h₂,h₃,h₄⟩ := atCoef ((m:ℝ)/F)
  interval_cases j
  · simpa [atEntry, coef, atD] using atan0_model hm
  all_goals
    simp only [atEntry, h₁,h₂,h₃,h₄]
    apply floor_model (by positivity)
    push_cast
    field_simp
    ring

theorem Models.atanT {s : T} {v : Fn} (hs : Models s v) :
    Models (Trial.atanT s) (fun p => Real.arctan (v p)) := by
  let m := (center s).toNat
  let x := (m:ℝ)/F
  let r := Trial.radius s
  have data (ht : (center s ≥ 0 && m ≤ 3*F && r < F) = true) :
      0 ≤ center s ∧ m ≤ 3*F ∧ r < F := by simpa [and_assoc] using ht
  apply poly_rule (d := atEntry m) (c := coef atD x) hs
  · intro test j hj
    exact atEntry_model (data test).2.1 hj
  · intro test ok
    obtain ⟨hc, _, hr⟩ := data test
    have hu := hs.radius ok
    have hlt : rad s < 1 := (div_lt_one Fpos).mpr (by exact_mod_cast hr)
    have hx : mid s = x := by
      unfold mid x m
      rw [← Int.cast_natCast (R := ℝ) (center s).toNat, Int.toNat_of_nonneg hc]
    have tail := geomTail (by decide : 0 < 5) (d := 1) (r := r) (by simpa using hr)
    norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, div_one] at tail
    refine (majorant hu hu.1 hlt ?_ ?_).mono tail
    · intro p hp
      have hh := (hu.pointwise hp).trans_lt hlt
      simpa [const, hx] using atSeries x _ hh
    · intro n
      rw [pow_add, mul_comm (rad s^n), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu.1 _)
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu.1 _)
      refine (atMajor (n+4) x).trans ?_
      rw [one_div, Nat.cast_add, Nat.cast_ofNat]
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) n]

end
end Enclosure
