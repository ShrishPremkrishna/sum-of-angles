import AngleSum.Bounds.Pivot

/-! Average the three cyclic copies of (I), then combine the resulting
linear estimate with the trace inequality. -/

noncomputable section
namespace FejesToth.Angles
open Module Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {ι : Type*} [Fintype ι]

def triple (m : ι → ℝ) (A : ι → ι → ι → ℝ) : ℝ := ∑ i, m i * energy m (A i)

theorem cyclic (m : ι → ℝ) (A : ι → ι → ι → ℝ) :
    triple m (fun i j k => A j k i) = triple m A := by
  unfold triple energy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def atPivot (x : ι → E) (i j k : ι) :=
  pivot ⟪x j,x k⟫ ⟪x i,x j⟫ ⟪x i,x k⟫

theorem average_I (hI : FejesToth.I) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    triple m (atPivot x) ≤ (∑ i, m i) * energy m (fun i j => J (K ⟪x i,x j⟫)) := by
  let T := atPivot x
  let F := fun (_ j k : ι) => J (K ⟪x j,x k⟫)
  have H (i j k : ι) : T i j k + T k i j + T j k i ≤ F i j k + F k i j + F j k i := by
    dsimp only [T, F, atPivot]
    rw [real_inner_comm (x i) (x k), real_inner_comm (x j) (x k),
      real_inner_comm (x i) (x j)]
    exact hI _ _ _ (unit_inner (hx j) (hx k)) (unit_inner (hx i) (hx j))
      (unit_inner (hx i) (hx k)) (gram_nonneg (hx i) (hx j) (hx k))
  have H' : triple m T + triple m (fun i j k => T k i j) + triple m (fun i j k => T j k i) ≤
      triple m F + triple m (fun i j k => F k i j) + triple m (fun i j k => F j k i) := by
    unfold triple energy
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (H i j k) (mul_nonneg (hm j) (hm k))) (hm i)
  have he : triple m F = (∑ i, m i) * energy m (fun i j => J (K ⟪x i,x j⟫)) := by
    rw [Finset.sum_mul]
    rfl
  rw [cyclic m T, cyclic m F, cyclic m (fun i j k => T j k i),
    cyclic m (fun i j k => F j k i), cyclic m T, cyclic m F, he] at H'
  change triple m T ≤ _
  linarith

theorem averaged_bound [FiniteDimensional ℝ E] (hI : FejesToth.I)
    {n : ℕ} (hn : 0 < n) (hd : finrank ℝ E = n+1)
    (ih : ∀ v : E, ‖v‖ = 1 → Bound ι (ℝ ∙ v)ᗮ n)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i)^2 + 2 * energy m (fun i j => ⟪x i,x j⟫^2) ≤
      ((n:ℝ)+1+2) * energy m (fun i j => J (K ⟪x i,x j⟫)) := by
  let M := ∑ i, m i
  let A := fun i j => K ⟪x i,x j⟫
  let d : ℝ := n+1
  have hp : 0 < d := by unfold d; positivity
  by_cases h0 : ∀ i, m i = 0
  · simp [energy, h0]
  obtain ⟨i,hi⟩ := not_forall.mp h0
  have hM : 0 < M := Finset.sum_pos' (fun i _ => hm i)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hm i) (Ne.symm hi)⟩
  have : Fact (finrank ℝ E = n+1) := ⟨hd⟩
  have h1 : M * M^2 - 2*f*M*energy m (fun i j => D (A i j)) ≤ d * triple m (atPivot x) := by
    have hsum : energy m (fun i j => D (A i j)) =
        ∑ i, m i * ∑ j, m j * D (A i j) := by simp only [energy, Finset.mul_sum, mul_assoc]
    rw [hsum, triple, show M * M^2 = ∑ i, m i * M^2 from Finset.sum_mul _ _ _,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum _ _ d]
    refine Finset.sum_le_sum fun i _ => ?_
    have hne : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
    have hl := pivot_lower hn (x i) (hx i)
      (finrank_orthogonal_span_singleton (n := n) hne) (ih _ (hx i)) x hx m hm
    unfold M A atPivot d
    linarith [mul_le_mul_of_nonneg_left hl (hm i)]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (average_I hI x hx m hm) hp.le)
  have hid : energy m (fun i j => J (A i j)) =
      energy m (fun i j => ⟪x i,x j⟫^2) + f * energy m (fun i j => D (A i j)) := by
    unfold energy
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [J, show Q (A i j) = _ from (K_facts (unit_inner (hx i) (hx j))).2.1]
    unfold f lam
    ring
  change M * M^2 - 2*f*M*energy m (fun i j => D (A i j)) ≤
    d * (M * energy m (fun i j => J (A i j))) at h2
  change M^2 + _ ≤ (d+2)*energy m (fun i j => J (A i j))
  apply le_of_mul_le_mul_left _ hM
  linarith [congrArg (fun y => M*y) hid]

theorem bound_one [FiniteDimensional ℝ E] (hd : finrank ℝ E = 1) : Bound ι E 1 := by
  intro x hx m _
  have he (i j : ι) : J (K ⟪x i,x j⟫) = 1 := by
    have : Fact (finrank ℝ E = 0+1) := ⟨hd⟩
    have hne : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
    have : Subsingleton (ℝ ∙ x i)ᗮ := finrank_zero_iff.mp
      (finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 0) hne)
    rw [(residual_norm (hx i) (hx j)).2 (Subsingleton.elim _ _)]
    simp [J, D, Q, h]
  simp only [energy, he, mul_one, Nat.cast_one, div_one, sq, Finset.sum_mul_sum]
  exact le_rfl

theorem bound_all [FiniteDimensional ℝ E] (hI : FejesToth.I) {n : ℕ}
    (hn : 0 < n) (hd : finrank ℝ E = n) : Bound ι E n := by
  induction n generalizing E with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      exact bound_one hd
    have hn0 : 0 < n := Nat.pos_of_ne_zero hn'
    have : Fact (finrank ℝ E = n+1) := ⟨hd⟩
    intro x hx m hm
    have hstep := averaged_bound hI hn0 hd (ι := ι)
      (fun v hv => ih hn0 (finrank_orthogonal_span_singleton (n := n)
        (norm_ne_zero_iff.mp (by rw [hv]; norm_num : ‖v‖ ≠ 0)))) x hx m hm
    have htrace := trace_bound (hd.symm ▸ hn) x hx m
    rw [hd, Nat.cast_succ] at htrace
    rw [Nat.cast_succ]
    have hpos : 0 < (n:ℝ) + 1 := by positivity
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1+2 by positivity)
    unfold energy at *
    linarith [mul_div_cancel₀ ((∑ i, m i)^2) hpos.ne']

end FejesToth.Angles
