import AngleSum.ManyLines.Triples
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The induction on the number of lines, over all finite-dimensional spaces at once. Energies count
ordered pairs of different indices, so they are twice the sum over pairs. The step that removes one
line at random from the projected ones is written as a weighted sum. -/

noncomputable section
namespace FejesToth.ManyLines
open Real Submodule Module FejesToth.Angles
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι]

/-- A i j, but 0 on the diagonal. -/
def off (A : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else A i j

theorem off_comm {A : ι → ι → ℝ} (hA : ∀ i j, A i j = A j i) (i j : ι) : off A i j = off A j i := by
  simp only [off, hA i j, eq_comm]

/-- Removing one index. -/
theorem energy_erase {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (h0 : ∀ i, B i i = 0)
    (s : Finset ι) {i : ι} (hi : i ∈ s) :
    ∑ y ∈ s.erase i, ∑ z ∈ s.erase i, B y z = ∑ y ∈ s, ∑ z ∈ s, B y z - 2 * ∑ z ∈ s, B i z := by
  have h1 (y : ι) : ∑ z ∈ s.erase i, B y z = ∑ z ∈ s, B y z - B i y := by
    rw [← Finset.add_sum_erase s _ hi, hB y i]; ring
  simp only [h1, Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase s (fun y => ∑ z ∈ s, B y z) hi, ← Finset.add_sum_erase s (B i) hi, h0]
  ring

/-- If a bound holds for t and for t with any one index removed, it holds on average when z is
removed with probability w z. -/
theorem weighted_removal {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) (h0 : ∀ i, B i i = 0)
    (t : Finset ι) (w : ι → ℝ) (hw : ∀ z ∈ t, 0 ≤ w z) (h1 : ∑ z ∈ t, w z ≤ 1) {d : ℝ}
    (ht : 2 * (t.card - d) ≤ ∑ y ∈ t, ∑ z ∈ t, B y z)
    (hz : ∀ i ∈ t, 2 * (t.card - 1 - d) ≤ ∑ y ∈ t.erase i, ∑ z ∈ t.erase i, B y z) :
    2 * (t.card - d) - 2 * ∑ z ∈ t, w z ≤ ∑ y ∈ t, ∑ z ∈ t, B y z * (1 - w y - w z) := by
  have e1 := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1)
  have e2 := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((hz i hi).trans_eq (energy_erase hB h0 t hi)) (hw i hi)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e2
  have e3 : ∑ y ∈ t, ∑ z ∈ t, B y z * w y = ∑ i ∈ t, w i * ∑ z ∈ t, B i z :=
    Finset.sum_congr rfl fun y _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  have e4 : ∑ y ∈ t, ∑ z ∈ t, B y z * w z = ∑ i ∈ t, w i * ∑ z ∈ t, B i z := by
    rw [Finset.sum_comm, ← e3]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [hB]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, e3, e4]
  have e5 : ∑ i ∈ t, w i * (2 * ∑ z ∈ t, B i z) = 2 * ∑ i ∈ t, w i * ∑ z ∈ t, B i z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e5] at e2
  linarith

omit [DecidableEq ι] in
/-- A sum over ordered triples is nonnegative if its cyclic sums are. -/
theorem sum_cyclic_nonneg {G : ι → ι → ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, 0 ≤ G i j k + G j k i + G k i j) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G i j k := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G j k i = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G k i j = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, G i j k := by
    rw [← h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h3 := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    Finset.sum_nonneg fun k hk => h i hi j hj k hk
  simp only [Finset.sum_add_distrib, h1, h2] at h3
  linarith

/-- N - d ≤ E for the vectors with index in s, in every finite-dimensional space. -/
theorem energy_bound (n : ℕ) : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset ι) (x : ι → E), s.card = n → (∀ i ∈ s, ‖x i‖ = 1) →
      2 * ((s.card : ℝ) - finrank ℝ E) ≤ ∑ i ∈ s, ∑ j ∈ s, off (fun i j => K ⟪x i, x j⟫) i j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ s x hs hx
  set A := off fun i j => K ⟪x i, x j⟫ with hA
  have hAc (i j : ι) : A i j = A j i := off_comm (fun i j => by rw [real_inner_comm]) i j
  have hA0 (i : ι) : A i i = 0 := ite_eq_left rfl
  have hAn (i j : ι) : 0 ≤ A i j := by
    rw [hA, off]; split_ifs
    · exact le_rfl
    · exact K_nonneg _
  have card {i : ι} (hi : i ∈ s) : ((s.erase i).card : ℝ) = s.card - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.cast_pred (Finset.card_pos.mpr ⟨i, hi⟩)]
  have cardlt {i : ι} (hi : i ∈ s) : (s.erase i).card < n := hs ▸ Finset.card_erase_lt_of_mem hi
  -- a line with row sum at least 1 is removed
  by_cases hrow : ∃ i ∈ s, 1 ≤ ∑ j ∈ s, A i j
  · obtain ⟨i, hi, h1⟩ := hrow
    have := ih _ (cardlt hi) (s.erase i) x rfl fun j hj => hx j (Finset.mem_of_mem_erase hj)
    rw [← hA, energy_erase hAc hA0 s hi, card hi] at this
    linarith
  simp only [not_exists, not_and, not_le] at hrow
  -- otherwise no two lines are parallel
  have hlt {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : K ⟪x i, x j⟫ < 1 := by
    have h1 := Finset.single_le_sum (f := A i) (fun k _ => hAn i k) hj
    rw [show A i j = K ⟪x i, x j⟫ from ite_eq_right hij] at h1
    exact h1.trans_lt (hrow i hi)
  let T := fun i y z => K (projected ⟪x y, x z⟫ ⟪x i, x y⟫ ⟪x i, x z⟫)
  -- project along x i
  have step (i : ι) (hi : i ∈ s) : 2 * ((s.card : ℝ) - finrank ℝ E) - 2 * ∑ j ∈ s, A i j ≤
      ∑ y ∈ s.erase i, ∑ z ∈ s.erase i, off (T i) y z * (1 - A i y - A i z) := by
    let p := project (x i) (hx i hi)
    have hf : (finrank ℝ E : ℝ) = 1 + finrank ℝ (ℝ ∙ x i)ᗮ := by
      rw [← finrank_add_finrank_orthogonal (ℝ ∙ x i),
        finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hx i hi]; exact one_ne_zero))]
      push_cast; rfl
    have hp (y : ι) (hy : y ∈ s.erase i) : ‖p (x y)‖ = 1 :=
      project_norm _ (hx y (Finset.mem_of_mem_erase hy))
        (hlt hi (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    have hT {t : Finset ι} (ht : t ⊆ s.erase i) :
        ∑ y ∈ t, ∑ z ∈ t, off (fun y z => K ⟪p (x y), p (x z)⟫) y z =
          ∑ y ∈ t, ∑ z ∈ t, off (T i) y z :=
      Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => by
        simp only [off, T, p]
        rw [project_inner _ (hx y (Finset.mem_of_mem_erase (ht hy)))
          (hx z (Finset.mem_of_mem_erase (ht hz)))]
    have hr : ∑ z ∈ s.erase i, A i z = ∑ z ∈ s, A i z := by
      rw [← Finset.add_sum_erase s _ hi, hA0, zero_add]
    have h1 := ih _ (cardlt hi) (s.erase i) (fun y => p (x y)) rfl hp
    rw [hT subset_rfl] at h1
    have h2 := weighted_removal (B := off (T i))
      (off_comm fun y z => by
        simp only [T, projected, real_inner_comm (x y) (x z), mul_comm])
      (fun _ => ite_eq_left rfl) (s.erase i) (A i) (fun z _ => hAn i z)
      (by rw [hr]; exact (hrow i hi).le) h1 fun j hj => by
        have := ih _ ((Finset.card_erase_lt_of_mem hj).trans (cardlt hi)) ((s.erase i).erase j)
          (fun y => p (x y)) rfl fun y hy => hp y (Finset.mem_of_mem_erase hy)
        rwa [hT (Finset.erase_subset _ _), Finset.card_erase_of_mem hj,
          Nat.cast_pred (Finset.card_pos.mpr ⟨j, hj⟩)] at this
    rw [hr, card hi] at h2
    linarith
  -- average over i
  have hG := sum_cyclic_nonneg (G := fun i y z =>
      if y = i ∨ z = i ∨ y = z then 0 else term (x i) (x y) (x z)) s fun i hi j hj k hk => by
    by_cases hij : j = i
    · simp [hij]
    by_cases hki : k = i
    · simp [hki]
    by_cases hjk : j = k
    · simp [hjk]
    simp only [hij, hki, hjk, Ne.symm hij, Ne.symm hki, Ne.symm hjk, or_self, ite_false]
    exact triple (hx i hi) (hx j hj) (hx k hk)
  have hinner (i : ι) (hi : i ∈ s) : (∑ y ∈ s, ∑ z ∈ s,
      if y = i ∨ z = i ∨ y = z then 0 else term (x i) (x y) (x z)) =
      ∑ y ∈ s, ∑ z ∈ s, A y z - 2 * ∑ z ∈ s, A i z -
        ∑ y ∈ s.erase i, ∑ z ∈ s.erase i, off (T i) y z * (1 - A i y - A i z) := by
    rw [← energy_erase hAc hA0 s hi, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ hi]
    simp only [true_or, ite_true, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase s _ hi]
    simp only [true_or, or_true, ite_true, zero_add]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 := Finset.ne_of_mem_erase hy
    have h2 := Finset.ne_of_mem_erase hz
    by_cases hyz : y = z
    · simp [hyz, hA, off]
    · simp [h1, h2, h1.symm, h2.symm, hyz, hA, off, term, T]
  rw [Finset.sum_congr rfl hinner] at hG
  have hsum := Finset.sum_le_sum step
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hG hsum
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_of_mul_le_mul_left (a := (s.card : ℝ)) ?_ (by exact_mod_cast hne.card_pos)
    linarith

end FejesToth.ManyLines
