import AngleSum.PowerStatements
import AngleSum.Bounds.Pivot

/-! Facts about the angle between two lines, and about sets of lines any two of which are equal or
perpendicular: they lie on the axes of one orthonormal basis e, and then the power of the angle is
1 minus the sum over k of c k x * c k y, where c k marks the vectors on the k-th axis. -/

noncomputable section
namespace FejesToth.Angles
open Real Module
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem lineAngle_eq (x y : Space d) : lineAngle x y = 1 - K ⟪x,y⟫ := by
  rw [lineAngle, arccos, sub_div, div_self pi_div_two_pos.ne']
  rfl

theorem lineAngle_mem {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ lineAngle x y ∧ lineAngle x y ≤ 1 := by
  have h := (K_facts (unit_inner hx hy)).1
  rw [lineAngle_eq]
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem sin_lineAngle {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    sin (π * lineAngle x y / 2) ^ 2 = 1 - ⟪x,y⟫^2 := by
  have h := unit_inner hx hy
  rw [lineAngle, show π * (arccos |⟪x,y⟫| / (π/2)) / 2 = arccos |⟪x,y⟫| by field_simp,
    sin_arccos, sq_sqrt, sq_abs]
  exact sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (by rwa [abs_abs]))

theorem lineAngle_eq_one {x y : Space d} : lineAngle x y = 1 ↔ ⟪x,y⟫ = 0 := by
  rw [lineAngle, div_eq_one_iff_eq pi_div_two_pos.ne', arccos_eq_pi_div_two, abs_eq_zero]

theorem lineAngle_eq_zero {x y : Space d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lineAngle x y = 0 ↔ SameLine x y := by
  rw [lineAngle, div_eq_zero_iff, or_iff_left pi_div_two_pos.ne', arccos_eq_zero,
    (unit_inner hx hy).ge_iff_eq, abs_eq zero_le_one, SameLine,
    inner_eq_one_iff_of_norm_eq_one hx hy]
  refine or_congr_right ?_
  rw [← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx (by rwa [norm_neg]), inner_neg_right, neg_eq_iff_eq_neg]

theorem SameLine.symm {x y : Space d} : SameLine x y → SameLine y x := by
  rintro (h | h)
  · exact .inl h.symm
  · exact .inr (by rw [h, neg_neg])

theorem SameLine.trans {x y z : Space d} : SameLine x y → SameLine y z → SameLine x z := by
  rintro (rfl | rfl) (rfl | rfl)
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

/-- Unit vectors on lines that are pairwise equal or perpendicular lie on the axes of one
orthonormal basis. -/
theorem exists_axes (S : Set (Space d)) (hn : ∀ x ∈ S, ‖x‖ = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, SameLine x y ∨ ⟪x,y⟫ = 0) :
    ∃ e : OrthonormalBasis (Fin d) ℝ (Space d), ∀ x ∈ S, ∃ k, SameLine x (e k) := by
  let s : Setoid S := ⟨fun x y => SameLine (x : Space d) y,
    fun _ => .inl rfl, SameLine.symm, SameLine.trans⟩
  let T : Set (Space d) := Set.range fun q : Quotient s => (q.out : Space d)
  have hT : Orthonormal ℝ ((↑) : T → Space d) := by
    constructor
    · rintro ⟨_, q, rfl⟩
      exact hn _ q.out.2
    · rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩ hne
      refine (hS _ q.out.2 _ r.out.2).resolve_left fun h => hne ?_
      have : q = r := by rw [← q.out_eq, ← r.out_eq]; exact Quotient.sound h
      subst this
      rfl
  obtain ⟨u, b, hu, hb⟩ := hT.exists_orthonormalBasis_extension
  have hc : Fintype.card u = d := by
    rw [← finrank_eq_card_basis b.toBasis]
    simp [Space]
  let e := b.reindex (Fintype.equivFinOfCardEq hc)
  refine ⟨e, fun x hx => ?_⟩
  let q : Quotient s := Quotient.mk s ⟨x, hx⟩
  let i : u := ⟨(q.out : Space d), hu ⟨q, rfl⟩⟩
  refine ⟨Fintype.equivFinOfCardEq hc i, ?_⟩
  have he : e (Fintype.equivFinOfCardEq hc i) = (q.out : Space d) := by
    simp [e, hb, i]
  rw [he]
  exact SameLine.symm (Quotient.mk_out (s := s) ⟨x, hx⟩)

open scoped Classical in
/-- Marks the vectors on the k-th axis. -/
def mark (e : OrthonormalBasis (Fin d) ℝ (Space d)) (k : Fin d) (x : Space d) : ℝ :=
  if SameLine x (e k) then 1 else 0

variable (e : OrthonormalBasis (Fin d) ℝ (Space d))

theorem axis_unique {x : Space d} {k l : Fin d} (hk : SameLine x (e k)) (hl : SameLine x (e l)) :
    k = l := by
  by_contra hne
  have h := (lineAngle_eq_zero (e.orthonormal.1 k) (e.orthonormal.1 l)).mpr (hk.symm.trans hl)
  rw [lineAngle_eq_one.mpr (e.orthonormal.2 hne)] at h
  exact one_ne_zero h

theorem mark_eq {x : Space d} {k : Fin d} (hk : SameLine x (e k)) (j : Fin d) :
    mark e j x = if j = k then 1 else 0 := by
  classical
  have h : SameLine x (e j) ↔ j = k := ⟨fun h => axis_unique e h hk, fun h => h ▸ hk⟩
  simp only [mark, h]

theorem sum_mark {x : Space d} (hx : ∃ k, SameLine x (e k)) : ∑ j, mark e j x = 1 := by
  obtain ⟨k, hk⟩ := hx
  simp [mark_eq e hk]

theorem power_axes {p : ℝ} (hp : p ≠ 0) {x y : Space d}
    (hx : ∃ k, SameLine x (e k)) (hy : ∃ k, SameLine y (e k)) :
    lineAngle x y ^ p = 1 - ∑ j, mark e j x * mark e j y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hn {z : Space d} {i : Fin d} (h : SameLine z (e i)) : ‖z‖ = 1 := by
    rcases h with rfl | rfl
    · exact e.orthonormal.1 i
    · rw [norm_neg, e.orthonormal.1 i]
  simp only [mark_eq e hk, mark_eq e hl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split_ifs with h
  · subst h
    rw [(lineAngle_eq_zero (hn hk) (hn hl)).mpr (hk.trans hl.symm), zero_rpow hp, sub_self]
  · have : ⟪x,y⟫ = 0 := by
      have h0 := e.orthonormal.2 (Ne.symm h)
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [h0]
    rw [lineAngle_eq_one.mpr this, one_rpow, sub_zero]

/-- Among d numbers of given sum M the sum of squares is M²/d only when all are equal. -/
theorem sum_sq_eq_iff (hd : 0 < d) (a : Fin d → ℝ) {M : ℝ} (ha : ∑ k, a k = M) :
    ∑ k, a k ^ 2 = M^2 / d ↔ ∀ k, a k = M / d := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∑ k, (a k - M/d)^2 = ∑ k, a k ^ 2 - M^2/d := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [← sub_eq_zero, ← h, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, sub_eq_zero]

end FejesToth.Angles
