import AngleSum.Checker.TrigRounding

namespace Enclosure
open Trial Real
noncomputable section

theorem geomTail {r c d : ℕ} (hc : 0 < c) (hr : r < d*F) :
    ((r:ℝ)/F)^5 / (c * (d:ℝ)) * (1-((r:ℝ)/F)/d)⁻¹ ≤
      (↑(r^5 / (c*F^3*(d*F-r))+1 : ℕ) : ℝ)/F := by
  have hf := Fpos
  have hd : 0 < d := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hr)
  have he := (floorNat (r^5) (Nat.mul_pos (Nat.mul_pos hc
    (pow_pos (show 0 < F by decide) 3)) (Nat.sub_pos_of_lt hr))).2
  simp only [Nat.cast_mul, Nat.cast_sub hr.le] at he
  push_cast at he
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ hf]
  refine le_trans ?_ he.le
  rw [show 1 - (r:ℝ)/F/d = (d*F-r:ℝ)/(d*F) by field_simp]
  have hp : 0 < (d*F-r:ℝ) := sub_pos.mpr (by exact_mod_cast hr)
  field_simp
  exact le_rfl

theorem Models.trig {s : T} {v : Fn} (hs : Models s v) (b : Bool) :
    Models (Trial.trig s b) (fun p => if b then Real.sinc (v p) else sin (v p)) := by
  have htest (ht : (decide ((center s).natAbs ≤ 3*F) && decide (Trial.radius s < 6*F)) = true) :
      |mid s| ≤ 3 ∧ Trial.radius s < 6*F := by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
    refine ⟨?_, of_decide_eq_true h₂⟩
    rw [mid, abs_div, Nat.abs_cast, div_le_iff₀ Fpos, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast of_decide_eq_true h₁
  apply poly_rule (d := scEntry (center s) b) (c := coef (scD b) (mid s)) hs
  · intro test j _
    exact scEntry_model _ _ _ (htest test).1
  · intro test ok
    have hr := (htest test).2
    have hlt : rad s / 6 < 1 := by
      rw [div_lt_one (by norm_num : (0:ℝ) < 6), rad, div_lt_iff₀ Fpos]
      exact_mod_cast hr
    have hu := hs.radius ok
    have tail := geomTail (by decide : 0 < 20) hr
    norm_num only [Nat.cast_ofNat, show (20:ℝ)*6 = 120 by norm_num] at tail
    refine (majorant hu (div_nonneg hu.1 (by norm_num : (0:ℝ) ≤ 6)) hlt ?_
      (scMajor b (mid s) (rad s) hu.1)).mono tail
    intro p _
    simpa [const, scValue] using scSeries b (mid s) (v p - mid s)

theorem Models.sin {s : T} {v : Fn} (hs : Models s v) :
    Models (Trial.trig s false) (fun p => Real.sin (v p)) := hs.trig false

theorem Models.sinc {s : T} {v : Fn} (hs : Models s v) :
    Models (Trial.trig s true) (fun p => Real.sinc (v p)) := hs.trig true

end
end Enclosure
