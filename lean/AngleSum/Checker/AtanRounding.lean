import AngleSum.Checker.PiConstants
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

namespace Enclosure
open Trial Real Finset
noncomputable section

def atTerm (x : ℝ) (i : ℕ) := (-1:ℝ)^i * x^(2*i+1)
def atPrefix (x : ℝ) (k : ℕ) :=
  ∑ i ∈ range k, atTerm x i / ↑(2*i+1 : ℕ)

theorem atTruncate {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |(F:ℝ) * (arctan x - atPrefix x 33)| ≤ 1/4 := by
  have hs := (hasSum_nat_add_iff' 33).mpr
    (Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx]; linarith))
  have he := hs.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
      ((1/2:ℝ)^67)) (by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_nonneg hx,
      abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    refine (div_le_self (by positivity) (by simp; positivity)).trans ?_
    rw [show 2*(n+33)+1 = 67+2*n by omega, pow_add, pow_mul]
    gcongr
    norm_num
    nlinarith)
  rw [Real.norm_eq_abs] at he
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg F)).trans ?_
  norm_num [show F = 18446744073709551616 by decide]

theorem atSize (u k : ℕ) : atAux u k ≤ B/(2*(33-k)+1) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [atAux, show 33-(k+1) = 32-k by omega]
    exact Nat.sub_le _ _

theorem atStep {u : ℕ} (hu : u ≤ B) (k : ℕ) :
    let i := 32-k
    |(B:ℝ) / ↑(2*i+1 : ℕ) - (u:ℝ) * atAux u k / B - atAux u (k+1)| ≤ 2 := by
  let i := 32-k
  have hB : 0 < B := by decide
  have hsub : u * atAux u k / B ≤ B/(2*i+1) := by
    calc
      _ ≤ (B * atAux u k) / B := Nat.div_le_div_right (Nat.mul_le_mul_right _ hu)
      _ = _ := Nat.mul_div_cancel_left _ hB
      _ ≤ _ := (atSize u k).trans (Nat.div_le_div_left (by unfold i; omega) (by omega))
  have ha := floorNat B (Nat.succ_pos (2*i))
  have hb := floorNat (u*atAux u k) hB
  rw [Nat.cast_mul] at hb
  dsimp only
  rw [atAux, Nat.cast_sub hsub, abs_le]
  unfold i at *
  constructor <;> linarith

theorem squareFloor {x : ℝ} {t : ℕ} (hx : x ≤ 1/2) (ht : (t:ℝ) ≤ B*x)
    (ht' : B*x ≤ (t:ℝ)+1) :
    t*t/B ≤ B ∧ |(B:ℝ)*x^2 - ↑(t*t/B)| ≤ 2 := by
  have hb : (0:ℝ) < B := by exact_mod_cast (by decide : 0 < B)
  have h : (t:ℝ) ≤ B/2 := by nlinarith
  have h₁ : t ≤ B := by exact_mod_cast (by linarith : (t:ℝ) ≤ B)
  refine ⟨(Nat.div_le_div_right (Nat.mul_le_mul h₁ h₁)).trans
    (Nat.mul_div_cancel_left B (by decide : 0 < B)).le, ?_⟩
  have hf := floorNat (t*t) (by decide : 0 < B)
  rw [Nat.cast_mul] at hf
  have hl : (t:ℝ)*t/B ≤ B*x^2 := by
    rw [div_le_iff₀ hb]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2]
  have hu : (B:ℝ)*x^2 - 1 ≤ (t:ℝ)*t/B := by
    rw [le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (B:ℝ)*x-t ≤ 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) t] : 0 ≤ (B:ℝ)*x+t)]
  rw [abs_le]
  constructor <;> linarith

theorem atLocal {x : ℝ} {u : ℕ} (hu : u ≤ B) (he : |(B:ℝ)*x^2-u| ≤ 2) (k : ℕ) :
    |(B:ℝ) / ↑(2*(32-k)+1 : ℕ) - x^2 * atAux u k - atAux u (k+1)| ≤ 4 := by
  have hb : (0:ℝ) < B := by exact_mod_cast (by decide : 0 < B)
  have h : (atAux u k:ℝ)/B ≤ 1 := by
    rw [div_le_one hb]
    exact_mod_cast (atSize u k).trans (Nat.div_le_self _ _)
  have h₁ := mul_le_of_le_one_right (abs_nonneg ((B:ℝ)*x^2-u)) h
  rw [← abs_of_nonneg (show 0 ≤ (atAux u k:ℝ)/B by positivity), ← abs_mul] at h₁
  have h₂ := h₁.trans he
  have h₃ := atStep hu k
  dsimp only at h₃
  rw [show ((B:ℝ)*x^2-u)*(atAux u k/B) = x^2*atAux u k-u*atAux u k/(B:ℝ) by
    field_simp] at h₂
  rw [abs_le] at h₂ h₃ ⊢
  constructor <;> linarith

theorem atError {x : ℝ} {u : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hu : u ≤ B) (he : |(B:ℝ)*x^2-u| ≤ 2) (k : ℕ) (hk : k ≤ 33) :
    |(B:ℝ)*(atPrefix x 33 - atPrefix x (33-k)) - atTerm x (33-k) * atAux u k| ≤ 4*k := by
  induction k with
  | zero => simp [atAux]
  | succ k ih =>
    let i := 32-k
    have hp := ih (by omega)
    rw [show 33-k = i+1 by unfold i; omega,
      show atPrefix x (i+1) = atPrefix x i + atTerm x i / ↑(2*i+1 : ℕ) by
        rw [atPrefix, sum_range_succ]; rfl,
      show atTerm x (i+1) = -atTerm x i * x^2 by
        unfold atTerm; rw [show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add, pow_succ]; ring] at hp
    have hm : |atTerm x i| ≤ 1 := by
      simp only [atTerm, abs_mul, abs_pow, abs_of_nonneg hx, abs_neg, abs_one, one_pow, one_mul]
      exact pow_le_one₀ hx (by linarith)
    have hh := (abs_mul _ _).le.trans (mul_le_mul hm (atLocal hu he k) (abs_nonneg _) zero_le_one)
    rw [show 33-(k+1) = i by unfold i; omega, Nat.cast_succ]
    convert (abs_add_le _ _).trans (add_le_add hp hh) using 1
    · apply congrArg abs
      unfold i
      ring
    · ring

def atVal (t : ℕ) := t*atAux (t*t/B) 33 / (B*(1 <<< 32))

theorem atSmall {x : ℝ} {t : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (ht : (t:ℝ) ≤ B*x) (ht' : B*x ≤ (t:ℝ)+1) :
    |(F:ℝ)*arctan x - atVal t| ≤ 2 := by
  obtain ⟨hu,he⟩ := squareFloor hx' ht ht'
  have h := atError hx hx' hu he 33 le_rfl
  have hzero : atPrefix x 0 = 0 := by simp [atPrefix]
  rw [show 33-33 = 0 by decide, hzero, sub_zero, show atTerm x 0 = x by simp [atTerm]] at h
  let a := atAux (t*t/B) 33
  have hb : (0:ℝ) < B := by exact_mod_cast (by decide : 0 < B)
  have ha : (a:ℝ) ≤ B := by exact_mod_cast (atSize _ _).trans (Nat.div_le_self _ _)
  have e : |x*a - (t:ℝ)*a/B| ≤ 1 := by
    rw [show x*a - (t:ℝ)*a/B = (B*x-t)*((a:ℝ)/B) by field_simp, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht), abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/B)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht) ((div_le_one hb).mpr ha)).trans
      (by linarith)
  have hf := floorNat (t*a) (by decide : 0 < B*(1 <<< 32))
  rw [Nat.cast_mul, Nat.cast_mul, ← div_div] at hf
  have htr := atTruncate hx hx'
  change |(F:ℝ)*arctan x - ↑(t*a/(B*(1 <<< 32)))| ≤ 2
  generalize (↑(t*a/(B*(1 <<< 32)) : ℕ):ℝ) = v at hf ⊢
  generalize ((t:ℝ)*a/B) = w at e hf
  change |(B:ℝ)*atPrefix x 33 - x*a| ≤ 4*(33:ℕ) at h
  rw [abs_le] at h htr e ⊢
  norm_num only [show B = 79228162514264337593543950336 by decide,
    show F = 18446744073709551616 by decide, show (1 <<< 32:ℕ) = 4294967296 by decide,
    Nat.cast_ofNat] at hf htr h ⊢
  constructor <;> linarith only [hf,htr,h,e]

theorem quarterPiError : |(F:ℝ)*(π/4) - ↑(piHalf/2 : ℕ)| ≤ 2 := by
  have h := piHalf_error
  rw [show piHalf = 28976077832308491369 by decide] at h ⊢
  norm_num at h ⊢
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem atReduce {m : ℕ} (h₁ : F < 2*m) (h₂ : m ≤ 3*F) :
    let y := ((m:ℝ)-F)/(m+F:ℝ)
    let t := (m+F-2*min m F)*B/(m+F)
    |y| ≤ 1/2 ∧ (t:ℝ) ≤ B*|y| ∧ B*|y| ≤ (t:ℝ)+1 := by
  have hf := Fpos
  have he : (↑(m+F-2*min m F : ℕ):ℝ) = |(m:ℝ)-F| := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_min]
    rcases le_total (m:ℝ) F with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  dsimp only
  rw [abs_div, abs_of_pos (by positivity : 0 < (m+F:ℝ))]
  have h := floorNat ((m+F-2*min m F)*B) (show 0 < m+F from Nat.add_pos_right m (by decide))
  rw [Nat.cast_mul, he, Nat.cast_add m F, mul_comm _ (B:ℝ), mul_div_assoc] at h
  refine ⟨?_, h.1, h.2.le⟩
  rw [div_le_iff₀ (by positivity), abs_le]
  have h₃ : (F:ℝ) < 2*m := by exact_mod_cast h₁
  have h₄ : (m:ℝ) ≤ 3*F := by exact_mod_cast h₂
  constructor <;> linarith

theorem atAdd (m : ℕ) :
    arctan ((m:ℝ)/F) = π/4 + arctan (((m:ℝ)-F)/(m+F:ℝ)) := by
  have hf := Fpos
  have h : 1 * (((m:ℝ)-F)/(m+F:ℝ)) < 1 := by
    rw [one_mul, div_lt_one (by positivity)]
    linarith
  rw [← Real.arctan_one, Real.arctan_add h]
  congr 1
  field_simp
  ring_nf
  field_simp

theorem atan0_model {m : ℕ} (hm : m ≤ 3*F) :
    Models (atan0 m) (const (arctan ((m:ℝ)/F))) := by
  have hf := Fpos
  unfold atan0
  dsimp only
  split
  next h =>
    obtain ⟨hx,ht,ht'⟩ := atReduce h hm
    have e := atSmall (abs_nonneg _) hx ht ht'
    have hp := quarterPiError
    apply scalar_model
    rw [atAdd, Int.cast_add, Int.cast_natCast, Nat.cast_ofNat]
    split
    next hl =>
      have hy : ((m:ℝ)-F)/(m+F:ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hl.le)) (by positivity)
      rw [abs_of_nonpos hy, arctan_neg, abs_le] at e
      rw [Int.cast_neg, Int.cast_natCast, abs_le]
      rw [abs_le] at hp
      unfold atVal at e
      constructor <;> linarith only [hp,e]
    next hl =>
      have hy : 0 ≤ ((m:ℝ)-F)/(m+F:ℝ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt hl)) (by positivity)
      rw [abs_of_nonneg hy, abs_le] at e
      rw [Int.cast_natCast, abs_le]
      rw [abs_le] at hp
      unfold atVal at e
      constructor <;> linarith only [hp,e]
  next h =>
    apply scalar_model
    rw [Int.cast_natCast, Nat.cast_ofNat]
    have he : (↑(m*(1 <<< 32) : ℕ):ℝ) = B*((m:ℝ)/F) := by
      norm_num [show F = 18446744073709551616 by decide,
        show B = 79228162514264337593543950336 by decide, Nat.shiftLeft_eq]
      ring
    refine atSmall (by positivity) ?_ he.le (by rw [he]; linarith)
    rw [div_le_iff₀ hf]
    have h' : 2*(m:ℝ) ≤ F := by exact_mod_cast le_of_not_gt h
    linarith

end
end Enclosure
