import AngleSum.ManyLines.Statements
import AngleSum.ManyLines.Induction

/-! The theorems stated in `AngleSum.ManyLines.Statements`. No hypotheses are left. -/

namespace FejesToth.ManyLines
open Real Module FejesToth.Angles
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered pairs count every pair twice. -/
theorem two_pairSum (f : ℝ → ℝ) (x : ι → E) :
    2 * pairSum f x = ∑ i, ∑ j, off (fun i j => f ⟪x i, x j⟫) i j := by
  have h1 : pairSum f x = ∑ i, ∑ j, if j < i then f ⟪x i, x j⟫ else 0 := by
    rw [Finset.sum_comm]
    simp only [pairSum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm]
  rw [two_mul]
  nth_rewrite 2 [h1]
  simp only [pairSum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [off, h, h.ne, h.not_gt]
  · simp [off, h]
  · simp [off, h, h.ne', h.not_gt]

theorem energyBound : EnergyBound := by
  intro ι E _ _ _ _ _ x hx
  have := energy_bound _ Finset.univ x rfl fun i _ => hx i
  rw [← two_pairSum, Finset.card_univ] at this
  linarith

/-- The sum of the angles from the sum of K. -/
theorem angle_sum {N : ℕ} (x : Fin N → E) :
    pairSum (fun t => arccos |t|) x = ((N : ℝ) * (N - 1) / 2 - pairSum K x) * (π / 2) := by
  have h1 : 2 * pairSum (fun _ => 1) x = (N : ℝ) * (N - 1) := by
    rw [two_pairSum]
    have (i j : Fin N) : off (fun _ _ => (1 : ℝ)) i j = 1 - if i = j then 1 else 0 := by
      unfold off; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp
    ring
  have h2 : pairSum (fun t => arccos |t|) x = π / 2 * pairSum (fun _ => 1) x -
      π / 2 * pairSum K x := by
    simp only [pairSum, Finset.mul_sum, ← Finset.sum_sub_distrib, arccos, K_eq, mul_one]
  rw [h2]
  linear_combination (π / 4) * h1

theorem repeated_norm {d : ℕ} (hd : 0 < d) (e : OrthonormalBasis (Fin d) ℝ E) (N : ℕ) (i : Fin N) :
    ‖repeated hd e N i‖ = 1 := e.norm_eq_one _

/-- In the repeated basis i and i + d are the only parallel pairs, so there are N - d of them. -/
theorem repeated_energy {d N : ℕ} (hd : 0 < d) (hN : N ≤ 2 * d) (e : OrthonormalBasis (Fin d) ℝ E) :
    pairSum K (repeated hd e N) = ((N - d : ℕ) : ℝ) := by
  have h1 (i j : Fin N) : (if i < j then K ⟪repeated hd e N i, repeated hd e N j⟫ else 0) =
      if (j : ℕ) = i + d then 1 else 0 := by
    have hiff : (i < j ∧ (i : ℕ) % d = j % d) ↔ (j : ℕ) = i + d := by
      constructor
      · rintro ⟨h, hm⟩
        have h' : (i : ℕ) < j := h
        obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h'.le).mp hm
        have hj := j.isLt
        have hc1 : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · have : d * (c + 1 + 1) = d * c + 2 * d := by ring
            have := Nat.zero_le (d * c)
            omega
        subst hc1
        omega
      · intro h
        exact ⟨Fin.lt_def.mpr (by omega), by rw [h, Nat.add_mod_right]⟩
    unfold repeated
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases hij : i < j
    · by_cases hm : (i : ℕ) % d = j % d
      · rw [ite_eq_left hij, ite_eq_left (Fin.ext hm), ite_eq_left (hiff.mp ⟨hij, hm⟩), K, abs_one,
          arcsin_one, h, div_self (by positivity)]
      · have : ¬ (j : ℕ) = i + d := fun h => hm (hiff.mpr h).2
        simp [hij, hm, this, K]
    · have : ¬ (j : ℕ) = i + d := fun h => hij (hiff.mpr h).1
      simp [hij, this]
  have h2 (i : Fin N) : (∑ j : Fin N, if (j : ℕ) = i + d then (1 : ℝ) else 0) =
      if (i : ℕ) < N - d then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) + d then (1 : ℝ) else 0),
      Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    congr 1
    exact propext (by omega)
  simp only [pairSum, Finset.sum_filter, h1, h2]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < N - d then (1 : ℝ) else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_one]
  congr 1
  rw [show (Finset.range N).filter (· < N - d) = Finset.range (N - d) by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

theorem angleMaximum : AngleMaximum := by
  intro d N E _ _ hd hN e x hx
  have : FiniteDimensional ℝ E := e.toBasis.finiteDimensional_of_finite
  have hE := energyBound x hx
  rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin, Fintype.card_fin] at hE
  have h0 : 0 ≤ pairSum K x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => K_nonneg _
  rw [angle_sum, angle_sum, repeated_energy hd hN]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (by positivity)
  rcases le_total d N with h | h
  · rw [Nat.cast_sub h]; linarith
  · rwa [Nat.sub_eq_zero_of_le h, Nat.cast_zero]

theorem angleValue : AngleValue := by
  intro d N E _ _ hd h hN e
  exact ⟨repeated_norm hd e N, by rw [angle_sum, repeated_energy hd hN, Nat.cast_sub h]⟩

end FejesToth.ManyLines
