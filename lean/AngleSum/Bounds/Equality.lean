import AngleSum.Bounds.Finite

/-! Equality consequences requiring no strict version of the scalar inequality. -/

namespace FejesToth.Angles
open Module Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- Equality for the mixed functional forces equality in the trace bound. -/
theorem trace_of_mixed_eq (hI : FejesToth.I) {d : ℕ} (hd : 0 < d)
    (he : finrank ℝ E = d) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (heq : energy m (fun i j => J (K ⟪x i,x j⟫)) = (∑ i, m i)^2 / d) :
    energy m (fun i j => ⟪x i,x j⟫^2) = (∑ i, m i)^2 / d := by
  have ht := trace_bound (he.symm ▸ hd) x hx m
  rw [he] at ht
  refine le_antisymm ?_ ht
  cases d with
  | zero => omega
  | succ n =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_add, Nat.cast_one, div_one, energy, sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (mul_nonneg (hm i) (hm j)) ?_
      rw [← sq]
      simpa using sq_le_sq.mpr (show |⟪x i,x j⟫| ≤ |(1 : ℝ)| by
        simpa using unit_inner (hx i) (hx j))
    have : Fact (finrank ℝ E = n+1) := ⟨he⟩
    have hs := averaged_bound hI (Nat.pos_of_ne_zero hn) he (ι := ι)
      (fun v hv => bound_all hI (Nat.pos_of_ne_zero hn)
        (finrank_orthogonal_span_singleton (n := n)
          (norm_ne_zero_iff.mp (by rw [hv]; norm_num : ‖v‖ ≠ 0)))) x hx m hm
    rw [heq, Nat.cast_succ] at hs
    rw [Nat.cast_succ]
    linarith [mul_div_cancel₀ ((∑ i, m i)^2) (by positivity : (n:ℝ) + 1 ≠ 0)]

theorem trace_eq_unit {d : ℕ} (hd : 0 < d) (he : finrank ℝ E = d)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ)
    (ht : energy m (fun i j => ⟪x i,x j⟫^2) = (∑ i, m i)^2 / d)
    (v : E) (hv : ‖v‖ = 1) :
    (∑ i, m i * ⟪v,x i⟫^2) = (∑ i, m i) / d := by
  let M := ∑ i, m i
  let S := ∑ i, m i * ⟪v,x i⟫^2
  let t := M / d - S
  let y := fun i : Option ι => i.elim v x
  let w := fun i : Option ι => i.elim t m
  have hy : ∀ i, ‖y i‖ = 1 := by rintro (_|i); exact hv; exact hx _
  have h := trace_bound (he.symm ▸ hd) y hy w
  rw [he] at h
  simp only [Fintype.sum_option, y, w, Option.elim_none, Option.elim_some,
    Finset.sum_add_distrib, real_inner_self_eq_norm_sq v, hv, one_pow, mul_one,
    fun i => real_inner_comm v (x i), mul_comm (m _) t, mul_assoc t, ← Finset.mul_sum] at h
  change (t + M)^2 / d ≤ t*t + t*S + (t*S + energy m (fun i j => ⟪x i,x j⟫^2)) at h
  rw [ht] at h
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu : (t+M)^2 / d = t^2/d + 2*t*(M/d) + M^2/d := by ring
  rw [hu] at h
  have hne := div_nonneg (sq_nonneg t) hp.le
  have h0 : t^2 ≤ 0 := by
    change t^2 / d + 2*t*(M/d) + M^2/d ≤ t*t + t*S + (t*S + M^2/d) at h
    unfold t at *
    linarith
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))).symm

theorem mixed_equality (hI : FejesToth.I) {d N : ℕ} (hd : 0 < d)
    (x : Fin N → Space d) (hx : ∀ i, ‖x i‖ = 1)
    (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i)
    (heq : (∑ i, ∑ j, m i * m j * (3/5 * K ⟪x i,x j⟫ + 2/5 * ⟪x i,x j⟫^2)) =
      (∑ i, m i)^2 / d) :
    (∀ v : Space d, (∑ i, m i * ⟪v,x i⟫^2) = (∑ i, m i) / d * ‖v‖^2) ∧
    (∑ i, ∑ j, m i * m j * K ⟪x i,x j⟫) = (∑ i, m i)^2 / d := by
  have he : finrank ℝ (Space d) = d := by simp [Space]
  have hj : energy m (fun i j => J (K ⟪x i,x j⟫)) = (∑ i, m i)^2 / d := by
    rw [← heq]
    unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [J, D, (K_facts (unit_inner (hx i) (hx j))).2.1]
    unfold lam
    ring
  have ht := trace_of_mixed_eq hI hd he x hx m hm hj
  constructor
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    have hv' := norm_ne_zero_iff.mpr hv
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv']
    rw [← trace_eq_unit hd he x hx m ht _ hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, mul_pow, inv_pow]
    field_simp
  · have hcombine : 3/5 * (∑ i, ∑ j, m i * m j * K ⟪x i,x j⟫) +
        2/5 * energy m (fun i j => ⟪x i,x j⟫^2) = (∑ i, m i)^2 / d := by
      rw [← heq]
      simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith

end FejesToth.Angles
