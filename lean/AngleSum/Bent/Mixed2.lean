import AngleSum.Bent.Mixed

/-! The second mixed integral. -/
noncomputable section
namespace FejesToth.Bent
open Real intervalIntegral Set
open Finset (range sum_range_succ sum_mul mul_sum sum_congr)

set_option maxHeartbeats 4000000 in
theorem I2_bounds : |I2 - 2118129865/10^12| ≤ 1/10^11 := by
  have h := close (f := fun x => x*sin (π*x)) (g := fun x => x*Sin 9 (p*x)) (by fun_prop)
    (by unfold Sin; fun_prop) (ε := 1/10^11) (fun x hx => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx.1]
      have h := sin_close hx
      nlinarith [hx.1, hx.2, abs_nonneg (sin (π*x)-Sin 9 (p*x))])
  have e : ∫ x in (0:ℝ)..1/2, x*Sin 9 (p*x)*v x =
      ∑ j ∈ range 9, (-1)^j*(p)^(2*j+1)/(2*j+1).factorial*vom (j+1) := by
    rw [← moment_sum 9 _ (fun j => j+1)]
    refine integral_congr fun x _ => ?_
    simp only [Sin, mul_pow, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e] at h
  have hL := L_bounds
  change |I2-_| ≤ _ at h
  norm_num [sum_range_succ, vom, mom, p, Nat.factorial] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2, hL.1, hL.2]

end FejesToth.Bent
