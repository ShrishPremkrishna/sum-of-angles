import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Extend a bound for empirical pair energies to all probability measures.
Integrate out one more sample at a time. This keeps the diagonal explicit
and needs no construction of an infinite sequence of random variables. -/

namespace FejesToth.Angles
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Replace n out of k+n variables by independent samples from μ. -/
theorem sample_bound (F : X → X → ℝ) (c : ℝ)
    (hs : ∀ x y, F x y = F y x) (hd : ∀ x, F x x = 1)
    (hi : ∀ x, Integrable (F x) μ) (hp : Integrable (fun x => ∫ y, F x y ∂μ) μ)
    (hf : ∀ {k : ℕ} (x : Fin k → X), c * (k:ℝ)^2 ≤ ∑ i, ∑ j, F (x i) (x j))
    (n k : ℕ) (x : Fin k → X) :
    c * ((k:ℝ)+n)^2 ≤ (∑ i, ∑ j, F (x i) (x j)) +
      2*n*(∑ i, ∫ y, F (x i) y ∂μ) + n +
      (n:ℝ)*(n-1)*(∫ z, ∫ y, F z y ∂μ ∂μ) := by
  induction n generalizing k with
  | zero => simpa using hf x
  | succ n ih =>
    let P : X → ℝ := fun z => ∫ y, F z y ∂μ
    let S : X → ℝ := fun z => ∑ i, F (x i) z
    let A : ℝ := (∑ i, ∑ j, F (x i) (x j)) + 2*n*(∑ i, P (x i)) + (n+1) +
      (n:ℝ)*(n-1)*(∫ z, P z ∂μ)
    have h (z : X) : c * ((k:ℝ)+(n+1))^2 ≤ A + 2 * S z + 2*n*P z := by
      have h' := ih (k+1) (Fin.cons z x)
      simp only [Nat.cast_add, Nat.cast_one, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        hd, Finset.sum_add_distrib, fun i => hs z (x i)] at h'
      unfold A P S
      linarith
    have hiS : Integrable S μ := integrable_finsetSum _ fun i _ => hi (x i)
    have hiA : Integrable (fun z => A + 2 * S z) μ :=
      (integrable_const _).add (hiS.const_mul _)
    have h' := integral_mono (μ := μ) (integrable_const _) (hiA.add (hp.const_mul (2*n))) h
    simp only [Pi.add_apply] at h'
    rw [integral_add hiA (hp.const_mul _), integral_add (integrable_const _) (hiS.const_mul _),
      integral_const_mul (2 * (n:ℝ)), integral_const_mul (2:ℝ), integral_const, integral_const] at h'
    simp only [probReal_univ, one_smul] at h'
    unfold S at h'
    rw [integral_finsetSum _ (fun i _ => hi (x i))] at h'
    unfold A P at h'
    push_cast
    linarith

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [OpensMeasurableSpace X]

theorem probability_bound (F : X → X → ℝ) (c : ℝ)
    (hs : ∀ x y, F x y = F y x) (hd : ∀ x, F x x = 1)
    (hc : Continuous (Function.uncurry F))
    (hf : ∀ {k : ℕ} (x : Fin k → X), c * (k:ℝ)^2 ≤ ∑ i, ∑ j, F (x i) (x j)) :
    c ≤ ∫ z, ∫ y, F z y ∂μ ∂μ := by
  have hi (x : X) : Integrable (F x) μ :=
    (show Continuous (F x) from hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp := (hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (.of_compactSpace _)).integral_prod_left
  let R := ∫ z, ∫ y, F z y ∂μ ∂μ
  by_contra! h
  have hh : 0 < c - R := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((1-R)/(c-R))
  have hn' := (div_lt_iff₀ hh).mp hn
  have h' := sample_bound μ F c hs hd hi hp hf (n+1) 0 Fin.elim0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_add, mul_zero,
    Nat.cast_add, Nat.cast_one] at h'
  unfold R at hn' hh
  linarith [mul_lt_mul_of_pos_left hn' (show 0 < (n:ℝ)+1 by positivity),
    mul_pos (show 0 < (n:ℝ)+1 by positivity) hh]

end FejesToth.Angles
