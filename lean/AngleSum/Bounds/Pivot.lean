import AngleSum.Bounds.Arcsine
import AngleSum.Bounds.Geometry
import AngleSum.Bounds.Trace

/-! A single pivot. The tangent line to the square at the total mass
incorporates both Cauchy–Schwarz and the averaging step. -/
noncomputable section
namespace FejesToth.Angles
open Real Module Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {ι : Type*} [Fintype ι]

def energy (m : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * m j * A i j

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x,y⟫| ≤ 1 := by
  simpa only [hx, hy, one_mul] using abs_real_inner_le_norm x y

theorem kernel_lower (m b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) :
    (∑ i, m i * u (b i))^2 +
      energy (fun i => m i * l (b i)) (fun i j => J (K ⟪x i,x j⟫)) ≤
      energy m (fun i j => kernel (b i) (b j) ⟪x i,x j⟫) := by
  have hr : PSD (fun i j => ⟪x i,x j⟫) := Matrix.posSemidef_gram ℝ x
  have ht := hr.arcsin fun i j => unit_inner (hx i) (hx j)
  have hB : PSD (fun i j => B (b i) (b j) * ⟪x i,x j⟫ ^ 2) := by
    simp only [sq]
    exact Matrix.PosSemidef.hadamard (B_psd b hb) (Matrix.PosSemidef.hadamard hr hr)
  have hC : PSD (fun i j => C (b i) (b j) *
      ((3 * ⟪x i,x j⟫ + arcsin ⟪x i,x j⟫ / h) / 4)) := by
    simp only [div_eq_inv_mul]
    exact Matrix.PosSemidef.hadamard (C_psd b hb)
      (((Matrix.PosSemidef.smul hr (by norm_num : (0 : ℝ) ≤ 3)).add
        (Matrix.PosSemidef.smul ht (inv_nonneg.mpr h_pos.le))).smul
          (by norm_num : (0 : ℝ) ≤ 4⁻¹))
  apply le_trans (le_add_of_nonneg_right (add_nonneg ((psd_iff.mp hB).2 m)
    ((psd_iff.mp hC).2 m)))
  unfold energy
  rw [sq, Finset.sum_mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq ?_
  dsimp only [kernel]
  rw [(K_facts (unit_inner (hx i) (hx j))).2.2]
  ring

theorem tangent {n p q M R : ℝ} (hn : 0 < n) (hr : p^2 + q^2/n ≤ R) :
    2*M*(p+q) - M^2 ≤ (n+1)*R := by
  have h := sq_nonneg ((n+1)*p - M)
  have h' := sq_nonneg ((n+1)*q - n*M)
  have hr' : q^2 ≤ (R-p^2)*n := (div_le_iff₀ hn).mp (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < n*(n+1) by positivity)
  linarith [mul_nonneg hn.le h, mul_le_mul_of_nonneg_left hr' (sq_nonneg (n+1))]

def Bound (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) : Prop :=
  ∀ (x : ι → E), (∀ i, ‖x i‖ = 1) → ∀ m : ι → ℝ, (∀ i, 0 ≤ m i) →
    (∑ i, m i)^2 / n ≤ energy m (fun i j => J (K ⟪x i,x j⟫))

theorem pivot_lower [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n)
    (v : E) (hv : ‖v‖ = 1) (hd : finrank ℝ (ℝ ∙ v)ᗮ = n)
    (ih : Bound ι (ℝ ∙ v)ᗮ n) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i)^2 - 2*f*(∑ i, m i)*(∑ i, m i * D (K ⟪v,x i⟫)) ≤
      (n+1 : ℝ) * energy m (fun i j => pivot ⟪x i,x j⟫ ⟪v,x i⟫ ⟪v,x j⟫) := by
  let e := stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ
  let k : Fin (finrank ℝ (ℝ ∙ v)ᗮ) := ⟨0, hd.symm ▸ hn⟩
  obtain ⟨p, hp, he⟩ := project_pivot hv (e k) (e.norm_eq_one k)
  let b := fun i => K ⟪v,x i⟫
  have hb (i : ι) := (K_facts (unit_inner hv (hx i))).1
  have hproj := ih (fun i => p (x i)) (fun i => hp _) (fun i => m i * l (b i))
    (fun i => mul_nonneg (hm i) (l_nonneg (hb i)))
  have hh := (add_le_add_right hproj ((∑ i, m i * u (b i))^2)).trans
    (kernel_lower m b hb _ (fun i => hp (x i)))
  have ht := tangent (M := ∑ i, m i) (by exact_mod_cast hn) hh
  have hid : (∑ i, m i * u (b i)) + (∑ i, m i * l (b i)) =
      (∑ i, m i) - f * (∑ i, m i * D (b i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u l
    ring
  rw [hid] at ht
  simp_rw [fun i j => he (x i) (x j) (hx i) (hx j)]
  unfold b at ht
  linarith

end FejesToth.Angles
