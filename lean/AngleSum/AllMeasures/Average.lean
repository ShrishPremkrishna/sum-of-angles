import AngleSum.AllMeasures.Pivot

/-! Dimension two follows from the low endpoint as well. In a one-dimensional
complement every projected correlation has square one. The only loss in the
pivot bound is then a multiple of D, which the trace inequality absorbs. -/
noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real Module Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def atPivot (s : ℝ) (x : ι → E) (i j k : ι) :=
  pivot s ⟪x j,x k⟫ ⟪x i,x j⟫ ⟪x i,x k⟫

theorem average {s : ℝ} (hI : Slack s) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    triple m (atPivot s x) ≤ (∑ i, m i) * energy m (fun i j => K ⟪x i,x j⟫) := by
  let T := atPivot s x
  let F := fun (_ j k : ι) => K ⟪x j,x k⟫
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
  have he : triple m F = (∑ i, m i) * energy m (fun i j => K ⟪x i,x j⟫) := by
    rw [Finset.sum_mul]
    rfl
  rw [cyclic m T, cyclic m F, cyclic m (fun i j k => T j k i),
    cyclic m (fun i j k => F j k i), cyclic m T, cyclic m F, he] at H'
  change triple m T ≤ _
  linarith

variable [FiniteDimensional ℝ E]

theorem dim_one (hd : finrank ℝ E = 1) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    K ⟪x,y⟫ = 1 := by
  have : Fact (finrank ℝ E = 0+1) := ⟨hd⟩
  have hne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have : Subsingleton (ℝ ∙ x)ᗮ := finrank_zero_iff.mp
    (finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 0) hne)
  exact (residual_norm hx hy).2 (Subsingleton.elim _ _)

theorem line_pivot (hd : finrank ℝ E = 1) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, m i)^2 / 2 - 1/4*(∑ i, m i)*(∑ i, m i*D (b i)) ≤
      energy m (fun i j => interp 0 (b i) (b j) ⟪x i,x j⟫) := by
  have he (i j : ι) : interp 0 (b i) (b j) ⟪x i,x j⟫ =
      1/2 - 1/8*(D (b i)+D (b j)) +
      bracket low.f 0 (b i) (b j) + 2*(weight low.f (b i)*weight low.f (b j)) +
      oddMix 0 (b i) (b j) ⟪x i,x j⟫ (arcsin ⟪x i,x j⟫/h) := by
    have hh := K_facts (unit_inner (hx i) (hx j))
    have h1 := dim_one hd (hx i) (hx j)
    have h2 : ⟪x i,x j⟫^2 = 1 := by rw [← hh.2.1,h1]; simp [Q,h]
    dsimp only [interp,mix,kernel,oddMix,odd,bracket]
    rw [hh.2.2,h1,h2]
    norm_num [low]
    ring
  have hB := bracket_psd b hb (F := low.f) (T := 0) (by norm_num [low]) (by norm_num [low])
  have hW := scale (outer fun i => weight low.f (b i)) (by norm_num : (0:ℝ) ≤ 2)
  have hC := odd_positive b hb x hx (s := 0) ⟨le_rfl,zero_le_one⟩
  have hD : (∑ i, m i)^2 / 2 - 1/4*(∑ i, m i)*(∑ i, m i*D (b i)) =
      energy m (fun i j => 1/2 - 1/8*(D (b i)+D (b j))) := by
    have ha : (∑ i, ∑ j, m i*m j*D (b i)) = (∑ i, m i*D (b i))*(∑ i, m i) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hc : (∑ i, ∑ j, m i*m j*D (b j)) = (∑ i, m i)*(∑ i, m i*D (b i)) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hd' : (∑ i, ∑ j, m i*m j) = (∑ i, m i)^2 := by rw [sq,Finset.sum_mul_sum]
    have eq (i j : ι) : m i*m j*(1/2-1/8*(D (b i)+D (b j))) =
        m i*m j/2 - 1/8*(m i*m j*D (b i)+m i*m j*D (b j)) := by ring
    have total : energy m (fun i j => 1/2 - 1/8*(D (b i)+D (b j))) =
        (∑ i, ∑ j, m i*m j)/2 - 1/8*((∑ i, ∑ j, m i*m j*D (b i))+
          (∑ i, ∑ j, m i*m j*D (b j))) := by
      simp only [energy,eq,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    rw [total,ha,hc,hd']
    ring
  simp only [he, energy_add]
  rw [hD]
  exact ((le_add_of_nonneg_right ((psd_iff.mp hB).2 m)).trans
    (le_add_of_nonneg_right ((psd_iff.mp hW).2 m))).trans
      (le_add_of_nonneg_right ((psd_iff.mp hC).2 m))

theorem dim_two (h₀ : Slack 0) (hd : finrank ℝ E = 2) : Bound ι E 2 := by
  intro x hx m hm
  let M := ∑ i, m i
  let A := fun i j => K ⟪x i,x j⟫
  by_cases h0 : ∀ i, m i = 0
  · simp [energy, h0]
  obtain ⟨i,hi⟩ := not_forall.mp h0
  have hM : 0 < M := Finset.sum_pos' (fun i _ => hm i)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hm i) (Ne.symm hi)⟩
  have : Fact (finrank ℝ E = 1+1) := ⟨hd⟩
  have hh : M * (M^2 / 2 - 1/4*energy m (fun i j => D (A i j))) ≤
      triple m (atPivot 0 x) := by
    have hsum : energy m (fun i j => D (A i j)) =
        ∑ i, m i * ∑ j, m j * D (A i j) := by simp only [energy, Finset.mul_sum, mul_assoc]
    rw [hsum, mul_sub, show M * (M^2/2) = ∑ i, m i * (M^2/2) from Finset.sum_mul _ _ _,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, triple]
    refine Finset.sum_le_sum fun i _ => ?_
    have hne : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
    have he := finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hne
    let e := stdOrthonormalBasis ℝ (ℝ ∙ x i)ᗮ
    let k : Fin (finrank ℝ (ℝ ∙ x i)ᗮ) := ⟨0,by omega⟩
    obtain ⟨p,hp,ep⟩ := project_pivot 0 (hx i) (e k) (e.norm_eq_one k)
    unfold atPivot
    simp_rw [fun j k => ep (x j) (x k) (hx j) (hx k)]
    have hl := line_pivot he (fun j => p (x j)) (fun j => hp _) m (A i)
      (fun j => (K_facts (unit_inner (hx i) (hx j))).1)
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hl (hm i)]
  have h1 : M^2 / 2 - 1/4*energy m (fun i j => D (A i j)) ≤ energy m A :=
    le_of_mul_le_mul_left (hh.trans (average h₀ x hx m hm)) hM
  have h2 := trace_bound (by omega : 0 < finrank ℝ E) x hx m
  rw [hd,Nat.cast_ofNat] at h2
  have h3 : energy m (fun i j => D (A i j)) = energy m A -
      energy m (fun i j => ⟪x i,x j⟫^2) := by
    simp only [energy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [D, show Q (A i j) = _ from (K_facts (unit_inner (hx i) (hx j))).2.1, mul_sub]
  rw [Nat.cast_ofNat]
  change M^2/2 ≤ energy m A
  change M^2/2 ≤ energy m (fun i j => ⟪x i,x j⟫^2) at h2
  linarith only [h1,h2,h3]

end FejesToth.AllMeasures
