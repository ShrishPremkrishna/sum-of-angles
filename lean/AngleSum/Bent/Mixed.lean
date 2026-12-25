import AngleSum.Bent.Integrals

/-! The three mixed integrals and the logarithm to eleven digits. -/
noncomputable section
namespace FejesToth.Bent
open Real intervalIntegral Set
open Finset (range sum_range_succ sum_mul mul_sum sum_congr)

theorem L_bounds : 35361166956/10^10 ≤ L ∧ L ≤ 35361167044/10^10 := by
  have e : L = 5*log 2 - log (1-7/103) := by
    rw [L, show (103/3:ℝ) = 2^5/(1-7/103) by norm_num, log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have h := abs_log_sub_add_sum_range_le (x := 7/103) (by rw [abs_of_pos] <;> norm_num) 9
  have h' := h.trans (b := _) (c := 1/10^11) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_le] at h'
  norm_num [sum_range_succ] at h'
  rw [e]
  constructor <;> linarith [h'.1, h'.2, log_two_gt_d9, log_two_lt_d9]

/-! The three integrals. -/

def I1 := ∫ x in (0:ℝ)..1/2, cos (π*x)*v x
def I2 := ∫ x in (0:ℝ)..1/2, x*sin (π*x)*v x
def I3 := ∫ x in (0:ℝ)..1/2, x*sin (3*π*x)*v x

set_option maxHeartbeats 4000000 in
theorem I1_bounds : |I1 - 8170825637/10^12| ≤ 1/10^11 := by
  have h := close (f := fun x => cos (π*x)) (g := fun x => Cos 9 (p*x)) (by fun_prop)
    (by unfold Cos; fun_prop) (fun x hx => cos_close hx)
  have e : ∫ x in (0:ℝ)..1/2, Cos 9 (p*x)*v x =
      ∑ j ∈ range 9, (-1)^j*p^(2*j)/(2*j).factorial*vom j := by
    refine Eq.trans (integral_congr fun x _ => ?_)
      (moment_sum 9 (fun j => (-1)^j*p^(2*j)/(2*j).factorial) (fun j => j))
    simp only [Cos, mul_pow]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e] at h
  have hL := L_bounds
  change |I1-_| ≤ _ at h
  norm_num [sum_range_succ, vom, mom, p, Nat.factorial] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2, hL.1, hL.2]

end FejesToth.Bent
