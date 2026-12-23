import AngleSum.Statements
import AngleSum.Bounds.Kernels

/-! Orthogonal projection and the sign conventions of ThreeLine. -/
noncomputable section
namespace FejesToth.Angles
open Real Submodule Module
open scoped RealInnerProductSpace InnerProductSpace

theorem h_pos : 0 < h := half_pos pi_pos

theorem K_facts {r : ℝ} (hr : |r| ≤ 1) :
    K r ∈ Set.Icc (0 : ℝ) 1 ∧ Q (K r) = r^2 ∧ |arcsin r / h| = K r := by
  have hp := arcsin_nonneg.mpr (abs_nonneg r)
  refine ⟨⟨div_nonneg hp h_pos.le, (div_le_one h_pos).mpr (arcsin_le_pi_div_two _)⟩, ?_, ?_⟩
  · rw [Q, K, mul_div_cancel₀ _ h_pos.ne', sin_arcsin (by linarith [abs_nonneg r]) hr, sq_abs]
  · rw [abs_div, abs_of_pos h_pos, K]
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.mpr h)]
    · rw [abs_of_nonpos h, arcsin_neg, abs_of_nonpos (arcsin_nonpos.mpr h)]

theorem parallel_kernel (c r : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    kernel 1 c r = u c ∧ kernel c 1 r = u c := by
  have hd : Q 1 = 1 := by simp [Q, h]
  have hw : w 1 = 1/2 := by unfold w J D lam f; rw [hd]; ring
  have hu : u 1 = 1 := by unfold u J D lam f; rw [hd]; ring
  have hl : l 1 = 0 := by unfold l J D lam f; rw [hd]; ring
  have hs : S₀ 1 c = w c := by rw [S₀, abs_of_nonneg (sub_nonneg.mpr hc.2), sub_sub_cancel]
  have hs' : S₀ c 1 = w c := by rw [S₀, abs_sub_comm]; exact hs
  have hp : P 1 c = w c := by rw [P, sub_self, zero_sub, abs_neg, abs_of_nonneg hc.1]
  have hp' : P c 1 = w c := by rw [P, sub_right_comm]; exact hp
  simp only [kernel, B, C, hl, hu, hs, hs', hp, hp', hw, show D 1 = 0 by rw [D, hd, sub_self]]
  constructor <;> ring

theorem signed_kernel (x y z : ℝ) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    pivot x y z = kernel (K y) (K z)
      (orient y * orient z * ((x - y*z) / (√(1-y^2) * √(1-z^2)))) := by
  have he (b c r : ℝ) (hc : C b c = 0) : kernel b c (-r) = kernel b c r := by
    simp only [kernel, hc, arcsin_neg, neg_div, abs_neg, neg_sq, zero_mul]
  have h0 : K 0 = 0 := by simp [K]
  by_cases hzero : y*z = 0
  · have hc : C (K y) (K z) = 0 := by
      rcases mul_eq_zero.mp hzero with rfl | rfl
      · simp [C, S₀, P, h0, abs_of_nonneg (K_facts hz).1.1,
          abs_of_nonneg (sub_nonneg.mpr (K_facts hz).1.2)]
      · simp [C, S₀, P, h0, abs_of_nonneg (K_facts hy).1.1,
          abs_of_nonneg (sub_nonneg.mpr (K_facts hy).1.2)]
    unfold pivot projection orient
    rw [ite_eq_right (not_lt.mpr hzero.ge)]
    split_ifs <;> simp [he _ _ _ hc]
  · unfold pivot projection orient
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hzero) with h | h <;>
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hzero) with k | k
    · simp [h, k, not_lt.mpr (mul_pos_of_neg_of_neg h k).le]
    · simp [h, not_lt.mpr k.le, mul_neg_of_neg_of_pos h k, ← neg_div]
    · simp [not_lt.mpr h.le, k, mul_neg_of_pos_of_neg h k, ← neg_div]
    · simp [not_lt.mpr h.le, not_lt.mpr k.le, not_lt.mpr (mul_pos h k).le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v y z : E}

def residual (v : E) (hv : ‖v‖ = 1) (y : E) : (ℝ ∙ v)ᗮ :=
  ⟨y - ⟪v,y⟫ • v, mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring)⟩

theorem residual_inner (hv : ‖v‖ = 1) (y z : E) :
    ⟪residual v hv y, residual v hv z⟫ = ⟪y,z⟫ - ⟪v,y⟫*⟪v,z⟫ := by
  change ⟪y - ⟪v,y⟫ • v, z - ⟪v,z⟫ • v⟫ = _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv, real_inner_comm v y]
  ring

theorem gram_nonneg (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ gram ⟪y,z⟫ ⟪v,y⟫ ⟪v,z⟫ := by
  have hh := sq_le_sq.mpr (show |⟪residual v hv y, residual v hv z⟫| ≤
      |‖residual v hv y‖ * ‖residual v hv z‖| by
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖residual v hv y‖ * ‖residual v hv z‖)]
    exact abs_real_inner_le_norm _ _)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    residual_inner, residual_inner, residual_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hy, hz] at hh
  unfold gram
  linarith

theorem residual_norm (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) :
    ‖residual v hv y‖ = √(1 - ⟪v,y⟫^2) ∧
    (residual v hv y = 0 → K ⟪v,y⟫ = 1) := by
  have he := residual_inner hv y y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy, one_pow, ← sq] at he
  refine ⟨by rw [← he, sqrt_sq (norm_nonneg _)], fun h0 => ?_⟩
  rw [h0, norm_zero] at he
  have hab : |⟪v,y⟫| = 1 := by
    rw [← sqrt_sq_eq_abs, show ⟪v,y⟫^2 = 1 by linarith, sqrt_one]
  rw [K, hab, arcsin_one]
  exact div_self h_pos.ne'

theorem project_pivot (hv : ‖v‖ = 1) (e : (ℝ ∙ v)ᗮ) (he : ‖e‖ = 1) :
    ∃ p : E → (ℝ ∙ v)ᗮ, (∀ y, ‖p y‖ = 1) ∧ ∀ y z : E, ‖y‖ = 1 → ‖z‖ = 1 →
      pivot ⟪y,z⟫ ⟪v,y⟫ ⟪v,z⟫ = kernel (K ⟪v,y⟫) (K ⟪v,z⟫) ⟪p y,p z⟫ := by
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
    rw [signed_kernel _ _ _ hy' hz']
    by_cases h1 : r y = 0
    · rw [(residual_norm hv hy).2 h1]
      exact (parallel_kernel _ _ (K_facts hz').1).1.trans
        (parallel_kernel _ _ (K_facts hz').1).1.symm
    by_cases h2 : r z = 0
    · rw [(residual_norm hv hz).2 h2]
      exact (parallel_kernel _ _ (K_facts hy').1).2.trans
        (parallel_kernel _ _ (K_facts hy').1).2.symm
    dsimp only [p]
    rw [ite_eq_right h1, ite_eq_right h2, real_inner_smul_left, real_inner_smul_right]
    unfold r
    rw [residual_inner, (residual_norm hv hy).1, (residual_norm hv hz).1]
    congr 1
    rw [div_mul_eq_div_div]
    ring

end FejesToth.Angles
