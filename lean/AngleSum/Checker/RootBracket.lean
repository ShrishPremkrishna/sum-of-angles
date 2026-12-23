import AngleSum.Checker.RootSeries
import AngleSum.Checker.Division

namespace Enclosure
open Trial Real
noncomputable section

def alpha (inv : Bool) : ℝ := if inv then -(1/2) else 1/2
theorem alpha_bound (inv : Bool) : |alpha inv| ≤ 1 := by
  cases inv <;> norm_num [alpha]

def radicand (m : ℕ) (inv : Bool) : ℕ := if inv then F^3/m else m*F

theorem bracket {m w : ℕ} {inv : Bool} (hm : 0 < m)
    (hlo : w*w ≤ radicand m inv) (hhi : radicand m inv < (w+1)^2) :
    let x := (m : ℝ) / F
    (w : ℝ) ≤ (F : ℝ) * x^(alpha inv) ∧ (F : ℝ) * x^(alpha inv) ≤ w+1 := by
  let x := (m : ℝ) / F
  have hf := Fpos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 < x := by unfold x; positivity
  have bounds : (radicand m inv : ℝ) ≤ ((F : ℝ) * x^(alpha inv))^2 ∧
      ((F : ℝ) * x^(alpha inv))^2 < (radicand m inv : ℝ)+1 := by
    cases inv
    · have e : ((F : ℝ) * x^(alpha false))^2 = (radicand m false : ℝ) := by
        simp only [alpha, Bool.false_eq_true, ite_false, ← Real.sqrt_eq_rpow,
          mul_pow, Real.sq_sqrt hx.le, radicand, Nat.cast_mul]
        unfold x
        field_simp
      rw [e]
      exact ⟨le_rfl, by linarith⟩
    · have e : ((F : ℝ) * x^(alpha true))^2 = (F : ℝ)^3/m := by
        simp only [alpha, ite_true, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
          mul_pow, inv_pow, Real.sq_sqrt hx.le]
        unfold x
        field_simp
      rw [e]
      rw [← Nat.cast_pow]
      exact floorNat (F^3) hm
  have lower : (w : ℝ)^2 ≤ radicand m inv := by rw [pow_two]; exact_mod_cast hlo
  have upper : (radicand m inv : ℝ)+1 ≤ (w+1 : ℝ)^2 := by
    exact_mod_cast (show radicand m inv + 1 ≤ (w+1)^2 from hhi)
  have hh : 0 < (F : ℝ) * x^(alpha inv) := by positivity
  exact ⟨le_of_sq_le_sq (lower.trans bounds.1) hh.le,
    le_of_sq_le_sq (bounds.2.le.trans upper) (by positivity)⟩

theorem tail_bound {m r w : ℕ} {y : ℝ} (hr : r < m)
    (hw : (F : ℝ)*y ≤ w+1) :
    y * (((r : ℝ)/F) / ((m : ℝ)/F))^5 * (1-((r : ℝ)/F)/((m : ℝ)/F))⁻¹ ≤
      (↑((w+1)*r^5 / (m^4*(m-r))+1 : ℕ) : ℝ)/F := by
  have hm : 0 < m := by omega
  have hf := Fpos
  have hr' : (r : ℝ) < m := by exact_mod_cast hr
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ)-r := by linarith
  have he := (floorNat ((w+1)*r^5) (show 0 < m^4*(m-r) from
    Nat.mul_pos (pow_pos hm _) (Nat.sub_pos_of_lt hr))).2
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hr.le] at he
  rw [Nat.cast_add _ 1, Nat.cast_one, le_div_iff₀ hf, div_div_div_cancel_right₀ hf.ne']
  refine le_trans ?_ he.le
  rw [show 1-(r : ℝ)/m = (m-r : ℝ)/m by field_simp]
  calc
    _ = ((F : ℝ)*y) * r^5 / (m^4*((m : ℝ)-r)) := by field_simp
    _ ≤ _ := by gcongr

end
end Enclosure
