import AngleSum.Checker.Composition
import AngleSum.Checker.Division
import AngleSum.Checker.Radius
import Mathlib.Analysis.Calculus.Taylor

/-! A derivative family gives both the scalar rounding estimate and
the power series needed by the enclosure rule. -/
namespace Enclosure
open Real Filter Topology Finset
noncomputable section

def Family (d : ℕ → ℝ → ℝ) := ∀ n x, HasDerivAt (d n) (d (n+1) x) x

def coef (d : ℕ → ℝ → ℝ) (x : ℝ) (j : ℕ) := d j x / j.factorial

theorem Family.remainder {d : ℕ → ℝ → ℝ} (hd : Family d) (x u : ℝ) (n : ℕ) :
    ∃ y, d 0 (x+u) - ∑ j ∈ range (n+1), coef d x j * u^j =
      coef d y (n+1) * u^(n+1) := by
  have it (j : ℕ) : iteratedDeriv j (d 0) = d j := by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ, ih]; exact funext fun t => (hd j t).deriv
  have cd (j : ℕ) : ContDiff ℝ j (d 0) := by
    apply contDiff_of_differentiable_iteratedDeriv (n := j)
    intro m _
    rw [it]
    exact fun t => (hd m t).differentiableAt
  by_cases he : x = x+u
  · have : u = 0 := by linarith
    subst u
    refine ⟨x, ?_⟩
    rw [sum_range_succ']
    simp [coef]
  obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he
    (by exact_mod_cast (cd (n+1)).contDiffOn)
  refine ⟨y, ?_⟩
  rw [taylor_within_apply, it, add_sub_cancel_left] at hy
  have e (j : ℕ) : ((j.factorial : ℝ)⁻¹ * u^j) •
      iteratedDerivWithin j (d 0) (Set.uIcc x (x+u)) x = coef d x j * u^j := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (cd j).contDiffAt Set.left_mem_uIcc, it, smul_eq_mul, coef]
    ring
  simp_rw [e] at hy
  rw [hy, coef]
  ring

theorem Family.series {d : ℕ → ℝ → ℝ} (hd : Family d) (x u : ℝ)
    {g : ℕ → ℝ} (hg : Summable g)
    (hb : ∀ n y, |coef d y (n+1)| * |u|^(n+1) ≤ g n) :
    HasSum (fun j => coef d x j * u^j) (d 0 (x+u)) := by
  have hs : Summable (fun j => ‖coef d x j * u^j‖) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact hb n x
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs, ← tendsto_add_atTop_iff_nat 1,
    tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hg.tendsto_atTop_zero
  obtain ⟨y, hy⟩ := hd.remainder x u n
  rw [norm_sub_rev, hy, Real.norm_eq_abs, abs_mul, abs_pow]
  exact hb n y

end
end Enclosure
