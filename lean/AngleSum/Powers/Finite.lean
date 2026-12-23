import AngleSum.Powers.Scalar
import AngleSum.Powers.Lines

/-! The bound for finite weighted sets, and its equality case. The mixed bound takes care of the sum
of the right sides of the scalar inequality. -/

noncomputable section
namespace FejesToth.Angles
open Real
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The right side of the scalar inequality at the angle between two lines. -/
def upper (x y : Space d) : ℝ := 1 - (3/5 * K ⟪x,y⟫ + 2/5 * ⟪x,y⟫^2)

theorem power_le_upper {p : ℝ} (hp : 7/6 ≤ p) {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lineAngle x y ^ p ≤ upper x y ∧
      (lineAngle x y ^ p = upper x y → SameLine x y ∨ ⟪x,y⟫ = 0) := by
  have hm := lineAngle_mem hx hy
  have h := power_scalar p (lineAngle x y) hp hm.1 hm.2
  have hu : 3/5 * lineAngle x y + 2/5 * sin (π * lineAngle x y / 2) ^ 2 = upper x y := by
    rw [sin_lineAngle hx hy, lineAngle_eq, upper]
    ring
  rw [hu] at h
  refine ⟨h.1, fun he => ?_⟩
  by_contra! hne
  exact (h.2 (hm.1.lt_of_ne' fun h0 => hne.1 ((lineAngle_eq_zero hx hy).mp h0))
    (hm.2.lt_of_ne fun h1 => hne.2 (lineAngle_eq_one.mp h1))).ne he

theorem sum_upper (hM : MixedBound) {N : ℕ} (hd : 0 < d) (x : Fin N → Space d)
    (hx : ∀ i, ‖x i‖ = 1) (m : Fin N → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∑ i, ∑ j, m i * m j * upper (x i) (x j) ≤ (∑ i, m i)^2 * (1 - 1/(d:ℝ)) := by
  have h := hM hd x hx m hm
  simp only [upper, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul_sum, ← sq,
    mul_one_div]
  linarith

theorem power_bound (hM : MixedBound) : PowerBound := by
  intro d N p hd hp x hx m hm
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (power_le_upper hp (hx i) (hx j)).1
      (mul_nonneg (hm i) (hm j))).trans (sum_upper hM hd x hx m hm)

/-- For vectors on the axes of an orthonormal basis the sum is explicit. -/
theorem sum_axes {N : ℕ} {p : ℝ} (hp : p ≠ 0) (x : Fin N → Space d) (m : Fin N → ℝ)
    (hm : ∀ i, 0 ≤ m i) (e : OrthonormalBasis (Fin d) ℝ (Space d))
    (he : ∀ i, 0 < m i → ∃ k, SameLine (x i) (e k)) :
    ∑ i, ∑ j, m i * m j * lineAngle (x i) (x j) ^ p =
        (∑ i, m i)^2 - ∑ k, (∑ i, m i * mark e k (x i))^2 ∧
      ∑ k, ∑ i, m i * mark e k (x i) = ∑ i, m i := by
  constructor
  · have h (i j : Fin N) : m i * m j * lineAngle (x i) (x j) ^ p =
        m i * m j - ∑ k, (m i * mark e k (x i)) * (m j * mark e k (x j)) := by
      rcases (hm i).eq_or_lt with hi | hi
      · simp [← hi]
      rcases (hm j).eq_or_lt with hj | hj
      · simp [← hj]
      rw [power_axes e hp (he i hi) (he j hj), mul_sub, mul_one, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    simp only [h, Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N)) (t := Finset.univ (α := Fin d))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hm i).eq_or_lt with hi | hi
    · simp [← hi]
    · rw [← Finset.mul_sum, sum_mark e (he i hi), mul_one]

theorem power_equality (hM : MixedBound) : PowerEquality := by
  classical
  intro d N p hd hp x hx m hm
  have hp0 : p ≠ 0 := by linarith
  have key (e : OrthonormalBasis (Fin d) ℝ (Space d))
      (he : ∀ i, 0 < m i → ∃ k, SameLine (x i) (e k)) :
      ∑ i, ∑ j, m i * m j * lineAngle (x i) (x j) ^ p = (∑ i, m i)^2 * (1 - 1/(d:ℝ)) ↔
        ∀ k, ∑ i with SameLine (x i) (e k), m i = (∑ i, m i) / d := by
    obtain ⟨h1, h2⟩ := sum_axes hp0 x m hm e he
    have h3 (k : Fin d) : ∑ i with SameLine (x i) (e k), m i = ∑ i, m i * mark e k (x i) := by
      simp only [mark, mul_ite, mul_one, mul_zero, Finset.sum_filter]
    simp only [h3]
    rw [← sum_sq_eq_iff hd _ h2, h1, mul_sub, mul_one, mul_one_div, sub_right_inj]
  constructor
  · intro heq
    have hle (i j : Fin N) : m i * m j * lineAngle (x i) (x j) ^ p ≤ m i * m j * upper (x i) (x j) :=
      mul_le_mul_of_nonneg_left (power_le_upper hp (hx i) (hx j)).1 (mul_nonneg (hm i) (hm j))
    have hs := le_antisymm (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j)
      ((sum_upper hM hd x hx m hm).trans heq.ge)
    have ha (i j : Fin N) := (Finset.sum_eq_sum_iff_of_le fun j _ => hle i j).mp
      ((Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ => hle i j).mp hs
        i (Finset.mem_univ _)) j (Finset.mem_univ _)
    obtain ⟨e, he⟩ := exists_axes {v | ∃ i, 0 < m i ∧ x i = v}
      (by rintro _ ⟨i, -, rfl⟩; exact hx i)
      (by
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        exact (power_le_upper hp (hx i) (hx j)).2
          (mul_left_cancel₀ (mul_pos hi hj).ne' (ha i j)))
    have he' (i : Fin N) (hi : 0 < m i) := he (x i) ⟨i, hi, rfl⟩
    exact ⟨e, he', (key e he').mp heq⟩
  · rintro ⟨e, he, h⟩
    exact (key e he).mpr h

end FejesToth.Angles
