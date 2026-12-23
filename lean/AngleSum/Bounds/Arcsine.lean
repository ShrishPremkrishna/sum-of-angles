import AngleSum.Bounds.Positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Positivity of entrywise arcsine. Iterate z ↦ (x² + z²)/2 from zero
to obtain 1 - √(1 - x²), then use a geometric sum for the derivative.
Monotonicity of the quadratic form handles the endpoints by continuity. -/

noncomputable section
namespace FejesToth.Angles
open Real Filter Topology

private def step (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (x^2 + step x n ^ 2) / 2

private theorem step_limit {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (step x) atTop (𝓝 (1 - √(1 - x^2))) := by
  have hx2 := sq_le_sq.mpr (show |x| ≤ |(1 : ℝ)| by simpa)
  have hb (n : ℕ) : step x n ∈ Set.Icc (0 : ℝ) 1 := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      rw [step]
      exact ⟨by positivity, by nlinarith [ih.1, ih.2]⟩
  have hm : Monotone (step x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (hb 1).1
    | succ n ih =>
      change (x^2 + step x n ^ 2) / 2 ≤ (x^2 + step x (n+1) ^ 2) / 2
      nlinarith [(hb n).1]
  have ht := tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  let L := ⨆ n, step x n
  have hL : L ≤ 1 := le_of_tendsto ht (Eventually.of_forall fun n => (hb n).2)
  have he : L = (x^2 + L^2)/2 := tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr ht)
    ((tendsto_const_nhds.add (ht.pow 2)).div_const 2)
  have hroot : √(1 - x^2) = 1 - L := by
    rw [show 1 - x^2 = (1 - L)^2 by nlinarith, sqrt_sq (by linarith : 0 ≤ 1 - L)]
  rwa [hroot, sub_sub_cancel]

variable {ι : Type*} {A : ι → ι → ℝ}

theorem PSD.sqrt_complement (ha : PSD A) (hb : ∀ i j, |A i j| ≤ 1) :
    PSD (fun i j => 1 - √(1 - A i j ^ 2)) := by
  have hp (n : ℕ) : PSD (fun i j => step (A i j) n) := by
    induction n with
    | zero => exact Matrix.PosSemidef.zero
    | succ n ih =>
      unfold PSD at ha ih ⊢
      simp only [step, sq, div_eq_inv_mul]
      exact ((ha.hadamard ha).add (ih.hadamard ih)).smul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  have ht : Tendsto (fun n => Matrix.of fun i j => step (A i j) n) atTop
      (𝓝 (Matrix.of fun i j => 1 - √(1 - A i j ^ 2))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => step_limit (hb i j)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto ht (Eventually.of_forall hp)

theorem PSD.arcsin_derivative (ha : PSD A) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i j, |t * A i j| < 1) :
    PSD (fun i j => 1 / √(1 - (t * A i j)^2) * A i j) := by
  let Z := fun i j => 1 - √(1 - (t * A i j)^2)
  have hz : PSD Z :=
    PSD.sqrt_complement (A := fun i j => t * A i j)
      (Matrix.PosSemidef.smul ha ht) fun i j => (hb i j).le
  let M := fun n : ℕ => Matrix.of fun i j => Z i j ^ n * A i j
  have hp (n : ℕ) : (M n).PosSemidef := by
    induction n with
    | zero => simpa [M] using (show (Matrix.of A).PosSemidef from ha)
    | succ n ih =>
      unfold M at *
      simp only [pow_succ', mul_assoc]
      exact Matrix.PosSemidef.hadamard hz ih
  refine PosSemidef.of_hasSum (L := .unconditional ℕ) (f := M) (Matrix.hasSum_iff.mpr ?_) hp
  intro i j
  have hs : (t * A i j)^2 < 1 := by
    simpa using (sq_lt_sq.mpr (show |t * A i j| < |(1 : ℝ)| by simpa using hb i j))
  have hl : 0 ≤ Z i j := sub_nonneg.mpr (sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩)
  have hu : Z i j < 1 := sub_lt_self _ (sqrt_pos.mpr (by linarith))
  simpa only [M, Matrix.of_apply, Z, one_div, sub_sub_cancel] using
    (hasSum_geometric_of_lt_one hl hu).mul_right (A i j)

theorem PSD.arcsin [Fintype ι] (ha : PSD A) (hb : ∀ i j, |A i j| ≤ 1) :
    PSD (fun i j => Real.arcsin (A i j)) := by
  refine psd_iff.mpr ⟨fun i j => congrArg Real.arcsin ((psd_iff.mp ha).1 i j), ?_⟩
  intro m
  let F (t : ℝ) := ∑ i, ∑ j, m i * m j * Real.arcsin (t * A i j)
  let G (t : ℝ) := ∑ i, ∑ j, m i * m j * (1 / √(1 - (t * A i j)^2) * A i j)
  have hl (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
      0 ≤ t ∧ ∀ i j, |t * A i j| < 1 := by
    rw [interior_Icc] at ht
    refine ⟨ht.1.le, fun i j => ?_⟩
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_right ht.1.le (hb i j)).trans_lt ht.2
  have hmono : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc _ _)
    · unfold F
      fun_prop
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hij := abs_lt.mp ((hl t ht).2 i j)
      have hd := (hasDerivAt_arcsin hij.1.ne' hij.2.ne).comp t
        ((hasDerivAt_id' t).mul_const (A i j))
      simpa only [one_mul, Function.comp_def] using hd.const_mul (m i * m j)
    · intro t ht
      exact (psd_iff.mp (ha.arcsin_derivative (hl t ht).1 (hl t ht).2)).2 m
  simpa [F] using hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

end FejesToth.Angles
