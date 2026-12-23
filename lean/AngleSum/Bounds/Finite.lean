import AngleSum.Bounds.Average
import AngleSum.Bounds.Ratio

/-! Consequences of the single scalar hypothesis in Euclidean space. -/

namespace FejesToth.Angles
open Real
open scoped RealInnerProductSpace

theorem mixed (hI : FejesToth.I) : MixedBound := by
  intro d N hd x hx m hm
  have h := bound_all (ι := Fin N) (E := Space d) hI hd (by simp [Space]) x hx m hm
  refine le_trans h (le_of_eq ?_)
  unfold energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [J, D, (K_facts (unit_inner (hx i) (hx j))).2.1]
  unfold lam
  ring

theorem uniform_mixed (hI : FejesToth.I) {d N : ℕ} (hd : 0 < d)
    (x : Fin N → Space d) (hx : ∀ i, ‖x i‖ = 1) :
    (N:ℝ)^2 / d ≤ 3/5 * (∑ i, ∑ j, K ⟪x i,x j⟫) +
      2/5 * (∑ i, ∑ j, ⟪x i,x j⟫^2) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using
    mixed hI hd x hx (fun _ => 1) (fun _ => zero_le_one)

theorem tight (hI : FejesToth.I) : TightBound := by
  intro d N hd x hx ht
  have hq : (∑ i, ∑ j, ⟪x i,x j⟫^2) = (N:ℝ)^2 / d := by
    simp only [fun i => ht (x i), hx, one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith [uniform_mixed hI hd x hx]

theorem angles (hI : FejesToth.I) : AngleBound := by
  intro d N hd x hx ht
  have he (a : ℝ) : arccos |a| = h - h * K a := by
    rw [K, mul_div_cancel₀ _ h_pos.ne']
    rfl
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ ≤ h * _
  linarith [mul_le_mul_of_nonneg_left (tight hI hd x hx ht) h_pos.le]

theorem universal (hI : FejesToth.I) : UniversalBound := by
  intro d N hd x hx
  have h := uniform_mixed hI hd x hx
  rw [mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.9476))
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hk := K_facts (unit_inner (hx i) (hx j))
  have hq := ratio hk.1
  rw [hk.2.1] at hq
  linarith [hk.1.1]

end FejesToth.Angles
