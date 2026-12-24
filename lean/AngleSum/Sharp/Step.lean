import AngleSum.Sharp.Lines
import AngleSum.Sharp.Statements
import AngleSum.AllMeasures.Average

/-! From dimension n to n+1, for any kernel that splits into positive parts. For a finite set of lines we
take the weights with the smallest sum. Then every line of positive weight has the same average
similarity with the others, and this pays for the terms with η. -/
noncomputable section
namespace FejesToth.Sharp
open FejesToth.Angles Real Module Submodule
open AllMeasures (add scale prod energy_add shifted)
open scoped RealInnerProductSpace InnerProductSpace

/-! Weights with the smallest sum. -/

section
variable {ι : Type*} [Fintype ι]

theorem best_weights [Nonempty ι] (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i) :
    ∃ m : ι → ℝ, (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1 ∧
      (∀ m' : ι → ℝ, (∀ i, 0 ≤ m' i) → ∑ i, m' i = 1 → energy m A ≤ energy m' A) ∧
      ∀ i, m i ≠ 0 → ∑ j, m j * A i j = energy m A := by
  classical
  let s : Set (ι → ℝ) := {m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1}
  have hc : ContinuousOn (fun m : ι → ℝ => energy m A) s := by unfold energy; fun_prop
  have hs' : IsCompact s := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_
      fun m (h : m ∈ s) => ⟨h.1, fun i => ?_⟩
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · exact (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2.le
  obtain ⟨m,⟨hm,h1⟩,hmin⟩ := hs'.exists_isMinOn
    ⟨Pi.single (Classical.arbitrary ι) 1, fun i => by
      by_cases hi : i = Classical.arbitrary ι
      · subst hi; simp
      · simp [hi], by simp⟩ hc
  have hmin' (m' : ι → ℝ) (h : ∀ i, 0 ≤ m' i) (h' : ∑ i, m' i = 1) :
      energy m A ≤ energy m' A := hmin (show m' ∈ s from ⟨h,h'⟩)
  refine ⟨m, hm, h1, hmin', ?_⟩
  let I := energy m A
  let U := fun i => ∑ j, m j * A i j
  have hI : ∑ i, m i * U i = I := by simp only [U, I, energy, Finset.mul_sum, mul_assoc]
  have hU (i : ι) : I ≤ U i := by
    by_contra hn
    have hn' : U i < I := not_le.mp hn
    let c := I - 2*U i + A i i
    let t := (I - U i)/(I - U i + |c| + 1)
    have hp : 0 < I - U i + |c| + 1 := by linarith [abs_nonneg c]
    have ht : 0 < t := div_pos (by linarith) hp
    have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith [abs_nonneg c])
    have htc : t*c ≤ I - U i := by
      calc t*c ≤ t*(I - U i + |c| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) ht.le
        _ = I - U i := div_mul_cancel₀ _ hp.ne'
    have hh := hmin' (fun j => (1-t)*m j + t*(if j = i then 1 else 0))
      (fun j => add_nonneg (mul_nonneg (by linarith) (hm j)) (by split_ifs <;> linarith))
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]; simp)
    have he : energy (fun j => (1-t)*m j + t*(if j = i then 1 else 0)) A =
        (1-t)^2*I + 2*t*(1-t)*U i + t^2*A i i := by
      have e1 : energy (fun j => (1-t)*m j + t*(if j = i then 1 else 0)) A =
          (1-t)^2*I + t*(1-t)*(∑ j, ∑ l, m j*(if l = i then 1 else 0)*A j l) +
          t*(1-t)*(∑ j, ∑ l, (if j = i then 1 else 0)*m l*A j l) +
          t^2*(∑ j, ∑ l, (if j = i then 1 else 0)*(if l = i then 1 else 0)*A j l) := by
        simp only [I, energy, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e1]
      have e2 : (∑ j, ∑ l, m j*(if l = i then 1 else 0)*A j l) = U i := by
        simp [U, hs _ i]
      have e3 : (∑ j, ∑ l, (if j = i then 1 else 0)*m l*A j l) = U i := by
        rw [Finset.sum_comm]; simp [U]
      have e4 : (∑ j, ∑ l, (if j = i then (1:ℝ) else 0)*(if l = i then 1 else 0)*A j l) = A i i := by
        simp
      rw [e2,e3,e4]
      ring
    rw [he] at hh
    change I ≤ _ at hh
    have : t*(2*(I - U i)) ≤ t*(t*c) := by unfold c; nlinarith
    linarith [le_of_mul_le_mul_left this ht]
  intro i hi
  have h0 : ∑ j, m j * (U j - I) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, hI]; ring
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hm j) (sub_nonneg.mpr (hU j))).mp h0 i (Finset.mem_univ i)
  linarith [(mul_eq_zero.mp h2).resolve_left hi]
end

/-- K is positive on every finite set of numbers in [0,1]. -/
def On (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : ι → ℝ), (∀ i, b i ∈ Set.Icc (0:ℝ) 1) → PSD (fun i j => K (b i) (b j))

/-- A kernel for the step from dimension n to n+1, in positive parts. -/
structure Splitting (n : ℕ) (k : ℝ → ℝ → ℝ → ℝ) where
  κ : Type
  fin : Fintype κ
  l : κ → ℝ → ℝ
  l_nonneg : ∀ i, ∀ b ∈ Set.Icc (0:ℝ) 1, 0 ≤ l i b
  η : ℝ → ℝ
  η_lt : ∀ b ∈ Set.Icc (0:ℝ) 1, η b < 1/2
  K0 : ℝ → ℝ → ℝ
  K1 : ℝ → ℝ → ℝ
  K2 : ℝ → ℝ → ℝ
  R : ℝ → ℝ → ℝ
  p0 : On K0
  p1 : On K1
  p2 : On K2
  pR : On R
  eq : ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1, ∀ r, k b c r =
    1/((n:ℝ)+1) + (η b*(c-1/((n:ℝ)+1)) + η c*(b-1/((n:ℝ)+1))) + K0 b c +
    ∑ i, l i b*l i c*(|arcsin r / h|-1/n) + K2 b c*(r^2-1/n) + K1 b c*r + R b c*(arcsin r / h)

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {k : ℝ → ℝ → ℝ → ℝ}

theorem projected (sp : Splitting n k) (hn : 0 < n) (hd : finrank ℝ E = n) (ih : AllMeasures.Bound ι E n)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (b : ι → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, m i)^2/((n:ℝ)+1) + 2*(∑ i, m i*sp.η (b i))*(∑ i, m i*(b i-1/((n:ℝ)+1))) ≤
      energy m (fun i j => k (b i) (b j) ⟪x i,x j⟫) := by
  let _ := sp.fin
  have hr : PSD (fun i j => ⟪x i,x j⟫) := Matrix.posSemidef_gram ℝ x
  have ht : PSD (fun i j => arcsin ⟪x i,x j⟫/h) := by
    simp only [div_eq_inv_mul]
    exact scale (hr.arcsin fun i j => unit_inner (hx i) (hx j)) (inv_nonneg.mpr h_pos.le)
  have hq : PSD (fun i j => ⟪x i,x j⟫^2 - 1/n) := by
    refine psd_iff.mpr ⟨fun i j => by rw [real_inner_comm], fun w => ?_⟩
    have := shifted (n := n) (m := w) (v := fun _ => 1) (A := fun i j => ⟪x i,x j⟫^2) (by
      simpa only [hd, energy, mul_one] using trace_bound (hd.symm ▸ hn) x hx w)
    simpa only [energy, one_mul, mul_one] using this
  have h0 := (psd_iff.mp (sp.p0 b hb)).2 m
  have h1 := (psd_iff.mp (prod (sp.p1 b hb) hr)).2 m
  have h2 := (psd_iff.mp (prod (sp.p2 b hb) hq)).2 m
  have hR := (psd_iff.mp (prod (sp.pR b hb) ht)).2 m
  have hW : 0 ≤ ∑ i, energy m (fun j l => sp.l i (b j)*sp.l i (b l)*(|arcsin ⟪x j,x l⟫ / h|-1/n)) :=
    Finset.sum_nonneg fun i _ => by
      have := shifted m (fun j => sp.l i (b j)) _ _ (ih x hx _
        (fun j => mul_nonneg (hm j) (sp.l_nonneg i _ (hb j))))
      simpa only [fun j l => (K_facts (unit_inner (hx j) (hx l))).2.2] using this
  have hc : energy m (fun _ _ => 1/((n:ℝ)+1)) = (∑ i, m i)^2/((n:ℝ)+1) := by
    simp only [energy, ← Finset.sum_mul, sq, Finset.sum_mul_sum]
    ring
  have hrow : energy m (fun i j => sp.η (b i)*(b j-1/((n:ℝ)+1)) + sp.η (b j)*(b i-1/((n:ℝ)+1))) =
      2*(∑ i, m i*sp.η (b i))*(∑ i, m i*(b i-1/((n:ℝ)+1))) := by
    rw [energy_add, mul_assoc, two_mul]
    congr 1
    · rw [energy, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [energy, Finset.sum_comm, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hs : energy m (fun i j => k (b i) (b j) ⟪x i,x j⟫) =
      energy m (fun _ _ => 1/((n:ℝ)+1)) +
      energy m (fun i j => sp.η (b i)*(b j-1/((n:ℝ)+1)) + sp.η (b j)*(b i-1/((n:ℝ)+1))) +
      energy m (fun i j => sp.K0 (b i) (b j)) +
      ∑ i, energy m (fun j l => sp.l i (b j)*sp.l i (b l)*(|arcsin ⟪x j,x l⟫ / h|-1/n)) +
      energy m (fun i j => sp.K2 (b i) (b j)*(⟪x i,x j⟫^2-1/n)) +
      energy m (fun i j => sp.K1 (b i) (b j)*⟪x i,x j⟫) +
      energy m (fun i j => sp.R (b i) (b j)*(arcsin ⟪x i,x j⟫/h)) := by
    have hw : ∑ i, energy m (fun j l => sp.l i (b j)*sp.l i (b l)*(|arcsin ⟪x j,x l⟫ / h|-1/n)) =
        energy m (fun j l => ∑ i, sp.l i (b j)*sp.l i (b l)*(|arcsin ⟪x j,x l⟫ / h|-1/n)) := by
      simp only [energy, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hw]
    simp only [← energy_add]
    exact congrArg _ (funext fun i => funext fun j => sp.eq _ (hb i) _ (hb j) _)
  rw [hs, hc, hrow]
  change 0 ≤ energy m _ at h0 h1 h2 hR
  linarith

theorem step (hk : Pivotal k) (hI : Lines k) (sp : Splitting n k) (hn : 0 < n)
    (hd : finrank ℝ E = n+1)
    (ih : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
      finrank ℝ F = n → AllMeasures.Bound ι F n) : AllMeasures.Bound ι E (n+1) := by
  intro x hx w hw
  let A := fun i j => K ⟪x i,x j⟫
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  rcases hW.eq_or_lt with h0|hW
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h0.symm
    simp [energy, fun i => hz i (Finset.mem_univ i)]
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at hW
  obtain ⟨m,hm,h1,hmin,hU⟩ := best_weights A (fun i j => by simp only [A, real_inner_comm])
  let I := energy m A
  let d : ℝ := (n:ℝ)+1
  have hdp : 0 < d := by unfold d; positivity
  have key : 1/d ≤ I := by
    by_contra hc
    have hc' : I < 1/d := not_le.mp hc
    have : Fact (finrank ℝ E = n+1) := ⟨hd⟩
    have hp (i : ι) (hi : m i ≠ 0) :
        I < energy m (fun j l => edge k ⟪x j,x l⟫ ⟪x i,x j⟫ ⟪x i,x l⟫) := by
      have hne : x i ≠ 0 := norm_ne_zero_iff.mp (by rw [hx i]; norm_num)
      have hr := finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hne
      let e := stdOrthonormalBasis ℝ (ℝ ∙ x i)ᗮ
      let q : Fin (finrank ℝ (ℝ ∙ x i)ᗮ) := ⟨0,by omega⟩
      obtain ⟨p,hp,ep⟩ := project_edge hk (hx i) (e q) (e.norm_eq_one q)
      simp_rw [fun j l => ep (x j) (x l) (hx j) (hx l)]
      have hb (j : ι) := (K_facts (unit_inner (hx i) (hx j))).1
      have hh := projected sp hn hr (ih hr) (fun j => p (x j)) (fun j => hp _) m hm
        (fun j => K ⟪x i,x j⟫) hb
      refine lt_of_lt_of_le ?_ hh
      have e1 : ∑ j, m j*(K ⟪x i,x j⟫-1/((n:ℝ)+1)) = I - 1/d := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
        rw [hU i hi]
      have e2 : ∑ j, m j*sp.η (K ⟪x i,x j⟫) < 1/2 := by
        have : 0 < ∑ j, m j*(1/2-sp.η (K ⟪x i,x j⟫)) :=
          Finset.sum_pos' (fun j _ => mul_nonneg (hm j) (by linarith [sp.η_lt _ (hb j)]))
            ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hm i) (Ne.symm hi))
              (by linarith [sp.η_lt _ (hb i)])⟩
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1] at this
        linarith
      rw [e1, h1]
      change I < 1^2/d + _
      have := mul_pos (sub_pos.mpr e2) (sub_pos.mpr hc')
      rw [one_pow]
      nlinarith
    have ha := average hI x hx m hm
    rw [h1, one_mul] at ha
    change triple m _ ≤ I at ha
    have : 0 < ∑ i, m i*(energy m (fun j l => edge k ⟪x j,x l⟫ ⟪x i,x j⟫ ⟪x i,x l⟫) - I) := by
      obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hz
        simp only [not_exists, not_not] at hz
        simp [hz] at h1
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _,
        mul_pos (lt_of_le_of_ne (hm i) (Ne.symm hi)) (sub_pos.mpr (hp i hi))⟩
      by_cases hj : m j = 0
      · simp [hj]
      · exact mul_nonneg (hm j) (sub_nonneg.mpr (hp j hj).le)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at this
    unfold triple at ha
    linarith
  let M := ∑ i, w i
  have h2 := key.trans (hmin (fun i => w i/M) (fun i => div_nonneg (hw i) hW.le)
    (by rw [← Finset.sum_div]; exact div_self hW.ne'))
  have h3 : energy (fun i => w i/M) A = energy w A/M^2 := by
    simp only [energy, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, le_div_iff₀ (by positivity)] at h2
  change M^2/((n+1:ℕ):ℝ) ≤ energy w A
  rw [Nat.cast_succ]
  calc M^2/((n:ℝ)+1) = 1/d*M^2 := by unfold d; ring
    _ ≤ _ := h2

/-- Dimensions above `a`, one after the other. -/
theorem climb {a top : ℕ} (ha : 0 < a)
    (low : ∀ {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {d : ℕ}, 0 < d → d ≤ a → finrank ℝ F = d → AllMeasures.Bound ι F d)
    (cert : ∀ n, a ≤ n → n < top → ∃ k, Pivotal k ∧ Lines k ∧ Nonempty (Splitting n k)) :
    WeightedBound top := by
  have main (d : ℕ) : 0 < d → d ≤ top → ∀ {ι F : Type} [Fintype ι] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [FiniteDimensional ℝ F], finrank ℝ F = d → AllMeasures.Bound ι F d := by
    induction d with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hu ι F _ _ _ _ he
      by_cases hn : n+1 ≤ a
      · exact low (by omega) hn he
      obtain ⟨k,hk,hI,⟨sp⟩⟩ := cert n (by omega) (by omega)
      exact step hk hI sp (by omega) he (fun e => ih (by omega) (by omega) e)
  intro d N hd hu
  exact main d hd hu (ι := Fin N) (F := Space d) (by simp [Space])

end FejesToth.Sharp
