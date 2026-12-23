import AngleSum.AllMeasures.Scalar
import AngleSum.Bounds.Geometry

/-! The signed projection from Bounds.Geometry applied to the interpolated
kernel. Parallel samples are mapped to a fixed unit vector. -/
noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real Submodule Module
open scoped RealInnerProductSpace InnerProductSpace

theorem kernel_parallel (p : Endpt) (c r : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    kernel p 1 c r = c+p.f/2*D c ∧ kernel p c 1 r = c+p.f/2*D c := by
  have hd : D 1 = 0 := by simp [D,Q,h]
  have hs : S p.f 1 c = weight p.f c := by
    rw [S, abs_of_nonneg (sub_nonneg.mpr hc.2), sub_sub_cancel]
  have hs' : S p.f c 1 = weight p.f c := by rw [S, abs_sub_comm]; exact hs
  have hp : P p.f 1 c = weight p.f c := by rw [P, sub_self, zero_sub, abs_neg, abs_of_nonneg hc.1]
  have hp' : P p.f c 1 = weight p.f c := by rw [P, sub_right_comm]; exact hp
  simp only [kernel, C, even, hs, hs', hp, hp', hd, ell, weight]
  constructor <;> ring

theorem parallel_kernel (s c r : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    interp s 1 c r = mix s (c+low.f/2*D c) (c+high.f/2*D c) ∧
    interp s c 1 r = mix s (c+low.f/2*D c) (c+high.f/2*D c) := by
  simp only [interp, (kernel_parallel _ c r hc).1, (kernel_parallel _ c r hc).2, and_self]

theorem signed_kernel (s x y z : ℝ) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    pivot s x y z = interp s (K y) (K z)
      (orient y * orient z * ((x - y*z) / (√(1-y^2) * √(1-z^2)))) := by
  have h0 : K 0 = 0 := by simp [K]
  by_cases hzero : y*z = 0
  · have hc (F : ℝ) : C F (K y) (K z) = 0 := by
      rcases mul_eq_zero.mp hzero with rfl | rfl
      · simp [C, S, P, h0, abs_of_nonneg (K_facts hz).1.1,
          abs_of_nonneg (sub_nonneg.mpr (K_facts hz).1.2)]
      · simp [C, S, P, h0, abs_of_nonneg (K_facts hy).1.1,
          abs_of_nonneg (sub_nonneg.mpr (K_facts hy).1.2)]
    unfold pivot projection orient
    rw [ite_eq_right (not_lt.mpr hzero.ge)]
    split_ifs <;> simp [interp, kernel, hc, arcsin_neg, neg_div]
  · unfold pivot projection orient
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hzero) with h | h <;>
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hzero) with k | k
    · simp [h, k, not_lt.mpr (mul_pos_of_neg_of_neg h k).le]
    · simp [h, not_lt.mpr k.le, mul_neg_of_neg_of_pos h k, ← neg_div]
    · simp [not_lt.mpr h.le, k, mul_neg_of_pos_of_neg h k, ← neg_div]
    · simp [not_lt.mpr h.le, not_lt.mpr k.le, not_lt.mpr (mul_pos h k).le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}

theorem project_pivot (s : ℝ) (hv : ‖v‖ = 1) (e : (ℝ ∙ v)ᗮ) (he : ‖e‖ = 1) :
    ∃ p : E → (ℝ ∙ v)ᗮ, (∀ y, ‖p y‖ = 1) ∧ ∀ y z : E, ‖y‖ = 1 → ‖z‖ = 1 →
      pivot s ⟪y,z⟫ ⟪v,y⟫ ⟪v,z⟫ = interp s (K ⟪v,y⟫) (K ⟪v,z⟫) ⟪p y,p z⟫ := by
  classical
  let r := residual v hv
  let p := fun y => if r y = 0 then e else (orient ⟪v,y⟫ / ‖r y‖) • r y
  refine ⟨p, ?_, ?_⟩
  · intro y
    dsimp only [p]
    split_ifs with h
    · exact he
    · have ho : |orient ⟪v,y⟫| = 1 := by unfold orient; split <;> simp
      rw [norm_smul, Real.norm_eq_abs, abs_div, ho, abs_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  · intro y z hy hz
    have hy' := abs_real_inner_le_norm v y
    have hz' := abs_real_inner_le_norm v z
    rw [hv, hy, one_mul] at hy'
    rw [hv, hz, one_mul] at hz'
    rw [signed_kernel s _ _ _ hy' hz']
    by_cases h1 : r y = 0
    · rw [(residual_norm hv hy).2 h1]
      exact (parallel_kernel s _ _ (K_facts hz').1).1.trans
        (parallel_kernel s _ _ (K_facts hz').1).1.symm
    by_cases h2 : r z = 0
    · rw [(residual_norm hv hz).2 h2]
      exact (parallel_kernel s _ _ (K_facts hy').1).2.trans
        (parallel_kernel s _ _ (K_facts hy').1).2.symm
    dsimp only [p]
    rw [ite_eq_right h1, ite_eq_right h2, real_inner_smul_left, real_inner_smul_right]
    unfold r
    rw [residual_inner, (residual_norm hv hy).1, (residual_norm hv hz).1]
    congr 1
    rw [div_mul_eq_div_div]
    ring

end FejesToth.AllMeasures
