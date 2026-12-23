import AngleSum.AllMeasures.Average
import AngleSum.Bounds.Measures

/-! Induction and passage from finite weighted configurations to arbitrary
Borel probabilities. Only the two endpoint inequalities remain as inputs. -/
noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real Module Submodule MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

theorem bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h₀ : Slack 0) (h₁ : Slack 1) {d : ℕ}
    (hd : 0 < d) (hu : d ≤ 24) (he : finrank ℝ E = d) : Bound ι E d := by
  induction d generalizing E with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      intro x hx m _
      change (∑ i, m i)^2 / ((1:ℕ):ℝ) ≤ _
      simp only [energy, fun i j => dim_one he (hx i) (hx j), mul_one, Nat.cast_one,
        div_one, sq, Finset.sum_mul_sum]
      exact le_rfl
    by_cases h1 : n = 1
    · subst n
      exact dim_two h₀ he
    obtain ⟨s,F,G,A,H,L,v⟩ := parameters (n := n) (by omega) (by omega)
    have hn : 0 < n := by omega
    have : Fact (finrank ℝ E = n+1) := ⟨he⟩
    intro x hx m hm
    by_cases hz : ∀ i, m i = 0
    · simp [energy, hz]
    obtain ⟨i,hi⟩ := not_forall.mp hz
    have hM : 0 < ∑ i, m i := Finset.sum_pos' (fun i _ => hm i)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hm i) (Ne.symm hi)⟩
    apply le_of_mul_le_mul_left _ hM
    apply le_trans _ (average (interpolate h₀ h₁ v.hs) x hx m hm)
    rw [Finset.sum_mul, triple, Nat.cast_succ]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i)
    have hne : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
    have hr := finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hne
    let e := stdOrthonormalBasis ℝ (ℝ ∙ x i)ᗮ
    let k : Fin (finrank ℝ (ℝ ∙ x i)ᗮ) := ⟨0,by omega⟩
    obtain ⟨p,hp,ep⟩ := project_pivot s (hx i) (e k) (e.norm_eq_one k)
    unfold atPivot
    simp_rw [fun j k => ep (x j) (x k) (hx j) (hx k)]
    exact projected_bound hn hr v (ih hn (by omega) hr) (fun j => p (x j))
      (fun j => hp _) m hm (fun j => K ⟪x i,x j⟫)
      (fun j => (K_facts (unit_inner (hx i) (hx j))).1)

theorem weighted_of (h₀ : Slack 0) (h₁ : Slack 1) : LowBound := by
  intro d N hd hu
  exact bound (E := Space d) (ι := Fin N) h₀ h₁ hd hu (by simp [Space])

theorem uniform_of (hw : LowBound) {d N : ℕ} (hd : 0 < d) (hu : d ≤ 24)
    (x : Fin N → Space d) (hx : ∀ i, ‖x i‖ = 1) :
    (N:ℝ)^2/d ≤ ∑ i, ∑ j, K ⟪x i,x j⟫ := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] using hw hd hu x hx (fun _ => 1) (fun _ => zero_le_one)

theorem radians_of (hw : LowBound) : LowAngleBound := by
  intro d N hd hu x hx
  have he (a : ℝ) : arccos |a| = h - h * K a := by
    rw [K, mul_div_cancel₀ _ h_pos.ne']
    rfl
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ ≤ h * _
  linarith [mul_le_mul_of_nonneg_left (uniform_of hw hd hu x hx) h_pos.le]

theorem probability_of (hw : LowBound) : MeasureLowBound := by
  intro d hd hu μ hμ
  apply probability_bound μ
  · intro x y
    rw [real_inner_comm]
  · intro x
    rw [real_inner_self_eq_norm_sq, sphere_unit, one_pow, K, abs_one, arcsin_one]
    exact div_self h_pos.ne'
  · unfold Function.uncurry K
    fun_prop
  · intro k x
    rw [one_div, inv_mul_eq_div]
    exact uniform_of hw hd hu (fun i => (x i : Space d)) (fun i => sphere_unit (x i))

theorem probability_radians_of (hp' : MeasureLowBound) : MeasureLowAngleBound := by
  intro d hd hu μ hμ
  let F := fun x y : Sphere d => K ⟪(x : Space d),(y : Space d)⟫
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry K; fun_prop
  have hp : Integrable (fun x => ∫ y, F x y ∂μ) μ :=
    (hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (.of_compactSpace _)).integral_prod_left
  have he (x : Sphere d) :
      (∫ y, arccos |⟪(x : Space d),(y : Space d)⟫| ∂μ) = h - h * (∫ y, F x y ∂μ) := by
    have he' (a : ℝ) : arccos |a| = h - h*K a := by rw [K, mul_div_cancel₀ _ h_pos.ne']; rfl
    have hi : Integrable (F x) μ := (show Continuous (F x) by unfold F K; fun_prop)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [he']
    unfold F at hi ⊢
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hp.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, mul_sub, mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hp' hd hu μ hμ) h_pos.le) _

end FejesToth.AllMeasures
