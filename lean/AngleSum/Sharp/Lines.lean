import AngleSum.Checker.ChartInterpret
import AngleSum.Bounds.Average
import AngleSum.Bounds.Geometry

/-! Three lines and one pivot, for any kernel k b c r with four simple properties. The order of the three
lines and their signs can be normalized, the sum over a finite set can be averaged, and the kernel
at a pivot is a function of unit vectors in the orthogonal complement. -/
noncomputable section
namespace FejesToth.Sharp
open Real FejesToth.Charts FejesToth.Angles Submodule Module
open scoped RealInnerProductSpace InnerProductSpace

/-- What the geometry needs of a kernel. At b = 0 the sign of the projection is free, and at b = 1 the
projection does not exist. -/
structure Pivotal (k : ℝ → ℝ → ℝ → ℝ) : Prop where
  swap : ∀ b c r, k b c r = k c b r
  flip : ∀ c ∈ Set.Icc (0:ℝ) 1, ∀ r, k 0 c (-r) = k 0 c r
  one : ∀ c ∈ Set.Icc (0:ℝ) 1, ∀ r r', k 1 c r = k 1 c r'
  diag : ∀ b ∈ Set.Icc (0:ℝ) 1, k b b 1 + 2*k 1 b 1 ≤ 2*b+1

def edge (k : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := k (K y) (K z) (projection x y z)
def Ordered (k : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  edge k x y z + edge k y z x + edge k z x y ≤ K x + K y + K z
/-- The inequality for three lines, in signed inner products. -/
def Lines (k : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → 0 ≤ gram x y z → Ordered k x y z

variable {k : ℝ → ℝ → ℝ → ℝ} (hk : Pivotal k)
include hk

theorem edge_symm (x y z : ℝ) : edge k x y z = edge k x z y := by
  unfold edge projection
  rw [hk.swap, mul_comm y z, mul_comm (√(1-y^2))]

theorem edge_even {x y z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) (e : y*z = 0) :
    edge k (-x) y z = edge k x y z := by
  have h0 : projection (-x) y z = -projection x y z := by simp [projection,e,neg_div]
  unfold edge
  rw [h0]
  rcases mul_eq_zero.mp e with rfl|rfl
  · rw [K_zero]
    exact hk.flip _ (K_facts hz).1 _
  · rw [K_zero, hk.swap, hk.swap _ 0]
    exact hk.flip _ (K_facts hy).1 _

theorem edge_congr {x y z X Y Z : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1) (ex : |x| = |X|) (ey : |y| = |Y|)
    (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) : edge k x y z = edge k X Y Z := by
  have ep : |y*z| = |Y*Z| := by rw [abs_mul,abs_mul,ey,ez]
  have ey' : y^2 = Y^2 := by rw [← sq_abs y,ey,sq_abs]
  have ez' : z^2 = Z^2 := by rw [← sq_abs z,ez,sq_abs]
  by_cases h : y*z = 0
  · have h' : Y*Z = 0 := abs_eq_zero.mp (by rw [← ep,h,abs_zero])
    have ht : edge k x y z = edge k x Y Z := by
      simp only [edge,projection,K,ey,ez,ey',ez',h,h']
    rw [ht]
    rcases abs_eq_abs.mp ex with ee|ee
    · rw [ee]
    · rw [ee,edge_even hk (ey ▸ hy) (ez ▸ hz) h']
  have hp : projection x y z = projection X Y Z := by
    unfold projection
    rw [ey',ez']
    congr 1
    apply mul_right_cancel₀ (abs_ne_zero.mpr h)
    have aux (a b : ℝ) : (if b < 0 then -(a-b) else a-b)*|b| = a*b-b^2 := by
      split
      · next hb => rw [abs_of_neg hb]; ring
      · next hb => rw [abs_of_nonneg (le_of_not_gt hb)]; ring
    rw [aux,ep,aux,← mul_assoc,← mul_assoc,e,mul_pow,mul_pow,ey',ez']
  simp only [edge,hp,K,ey,ez]

theorem ordered_congr {x y z X Y Z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (ex : |x| = |X|) (ey : |y| = |Y|) (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) (h : Ordered k X Y Z) :
    Ordered k x y z := by
  unfold Ordered at *
  rw [edge_congr hk hy hz ex ey ez e,edge_congr hk hz hx ey ez ex (by linarith),
    edge_congr hk hx hy ez ex ey (by linarith)]
  simpa only [K,ex,ey,ez] using h

theorem parallel_case {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : Ordered k x x 1 := by
  have hK : K x ∈ Set.Icc (0:ℝ) 1 := ⟨K_nonneg,K_le⟩
  have h1 : edge k 1 x x = k (K x) (K x) 1 := by
    unfold edge
    by_cases ex : x = 1
    · rw [ex,K_one]
      exact hk.one 1 ⟨zero_le_one,le_rfl⟩ _ _
    have hp : 0 < 1-x^2 := by
      nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx' ex)) (show 0 < 1+x by linarith)]
    rw [projection, ite_eq_right (not_lt_of_ge (mul_self_nonneg _)),← sq, ← sq,
      sq_sqrt hp.le,div_self hp.ne']
  unfold Ordered
  rw [h1, edge_symm hk x x 1]
  unfold edge
  rw [K_one, hk.one _ hK _ 1]
  linarith [hk.diag _ hK]

/-- It suffices to treat |x| ≤ y ≤ z < 1. -/
theorem lines_of (ordered : ∀ x y z : ℝ, |x| ≤ y → y ≤ z → z < 1 → 0 ≤ gram x y z →
    Ordered k x y z) : Lines k := by
  have step (x y z : ℝ) (hxy : |x| ≤ |y|) (hyz : |y| ≤ |z|) (hz : |z| ≤ 1)
      (hg : 0 ≤ gram x y z) : Ordered k x y z := by
    let X := if y*z < 0 then -x else x
    have hx : |x| = |X| := by unfold X; split <;> simp
    have ep : x*y*z = X * |y| * |z| := by
      rw [mul_assoc,mul_assoc X,← abs_mul]
      unfold X
      split
      · next h => rw [abs_of_neg h,neg_mul_neg]
      · next h => rw [abs_of_nonneg (le_of_not_gt h)]
    have eg : 0 ≤ gram X |y| |z| := by
      have e' : X^2 = x^2 := by rw [← sq_abs X,← hx,sq_abs]
      unfold gram at *
      rw [e',sq_abs,sq_abs]
      linarith
    apply ordered_congr hk (hxy.trans (hyz.trans hz)) (hyz.trans hz) hz hx (abs_abs _).symm
      (abs_abs _).symm ep
    rcases hz.eq_or_lt with rfl'|lt
    · rw [rfl'] at eg ⊢
      unfold gram at eg
      have e : X = |y| := by nlinarith [sq_nonneg (X-|y|)]
      rw [e]
      exact parallel_case hk (abs_nonneg _) (hyz.trans hz)
    · exact ordered _ _ _ (hx ▸ hxy) hyz lt eg
  intro x y z hx hy hz hg
  have cyc (a b c : ℝ) (e : Ordered k b c a) : Ordered k a b c := by unfold Ordered at *; linarith
  have rev (a b c : ℝ) (e : Ordered k a c b) : Ordered k a b c := by
    unfold Ordered at *
    rw [edge_symm hk a,edge_symm hk b,edge_symm hk c]
    linarith
  unfold gram at hg
  rcases le_total |x| |y| with hxy|hyx
  · rcases le_total |y| |z| with hyz|hzy
    · exact step _ _ _ hxy hyz hz hg
    rcases le_total |x| |z| with hxz|hzx
    · exact rev _ _ _ (step _ _ _ hxz hzy hy (by unfold gram; linarith))
    · exact cyc _ _ _ (cyc _ _ _ (step _ _ _ hzx hxy hy (by unfold gram; linarith)))
  · rcases le_total |x| |z| with hxz|hzx
    · exact rev _ _ _ (cyc _ _ _ (cyc _ _ _ (step _ _ _ hyx hxz hz (by unfold gram; linarith))))
    rcases le_total |y| |z| with hyz|hzy
    · exact cyc _ _ _ (step _ _ _ hyz hzx hx (by unfold gram; linarith))
    · exact rev _ _ _ (cyc _ _ _ (step _ _ _ hzy hyx hx (by unfold gram; linarith)))

/-! One pivot. -/

theorem signed_edge (x y z : ℝ) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    edge k x y z = k (K y) (K z)
      (orient y * orient z * ((x - y*z) / (√(1-y^2) * √(1-z^2)))) := by
  by_cases hzero : y*z = 0
  · have he : ∀ r, k (K y) (K z) (-r) = k (K y) (K z) r := by
      intro r
      rcases mul_eq_zero.mp hzero with rfl | rfl
      · rw [K_zero]; exact hk.flip _ (K_facts hz).1 r
      · rw [K_zero, hk.swap, hk.swap _ 0]; exact hk.flip _ (K_facts hy).1 r
    unfold edge projection orient
    rw [ite_eq_right (not_lt.mpr hzero.ge)]
    split_ifs <;> simp [he]
  · unfold edge projection orient
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hzero) with h | h <;>
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hzero) with j | j
    · simp [h, j, not_lt.mpr (mul_pos_of_neg_of_neg h j).le]
    · simp [h, not_lt.mpr j.le, mul_neg_of_neg_of_pos h j, ← neg_div]
    · simp [not_lt.mpr h.le, j, mul_neg_of_pos_of_neg h j, ← neg_div]
    · simp [not_lt.mpr h.le, not_lt.mpr j.le, not_lt.mpr (mul_pos h j).le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}

theorem project_edge (hv : ‖v‖ = 1) (e : (ℝ ∙ v)ᗮ) (he : ‖e‖ = 1) :
    ∃ p : E → (ℝ ∙ v)ᗮ, (∀ y, ‖p y‖ = 1) ∧ ∀ y z : E, ‖y‖ = 1 → ‖z‖ = 1 →
      edge k ⟪y,z⟫ ⟪v,y⟫ ⟪v,z⟫ = k (K ⟪v,y⟫) (K ⟪v,z⟫) ⟪p y,p z⟫ := by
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
    rw [signed_edge hk _ _ _ hy' hz']
    by_cases h1 : r y = 0
    · rw [(residual_norm hv hy).2 h1]
      exact hk.one _ (K_facts hz').1 _ _
    by_cases h2 : r z = 0
    · rw [(residual_norm hv hz).2 h2, hk.swap, hk.swap _ 1]
      exact hk.one _ (K_facts hy').1 _ _
    dsimp only [p]
    rw [ite_eq_right h1, ite_eq_right h2, real_inner_smul_left, real_inner_smul_right]
    unfold r
    rw [residual_inner, (residual_norm hv hy).1, (residual_norm hv hz).1]
    congr 1
    rw [div_mul_eq_div_div]
    ring

omit hk in
/-- The average of the inequality for three lines over a weighted finite set. -/
theorem average {ι : Type*} [Fintype ι] (hI : Lines k) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    triple m (fun i j l => edge k ⟪x j,x l⟫ ⟪x i,x j⟫ ⟪x i,x l⟫) ≤
      (∑ i, m i) * energy m (fun i j => K ⟪x i,x j⟫) := by
  let T := fun i j l => edge k ⟪x j,x l⟫ ⟪x i,x j⟫ ⟪x i,x l⟫
  let F := fun (_ j l : ι) => K ⟪x j,x l⟫
  have H (i j l : ι) : T i j l + T l i j + T j l i ≤ F i j l + F l i j + F j l i := by
    dsimp only [T, F]
    rw [real_inner_comm (x i) (x l), real_inner_comm (x j) (x l),
      real_inner_comm (x i) (x j)]
    exact hI _ _ _ (unit_inner (hx j) (hx l)) (unit_inner (hx i) (hx j))
      (unit_inner (hx i) (hx l)) (gram_nonneg (hx i) (hx j) (hx l))
  have H' : triple m T + triple m (fun i j l => T l i j) + triple m (fun i j l => T j l i) ≤
      triple m F + triple m (fun i j l => F l i j) + triple m (fun i j l => F j l i) := by
    unfold triple energy
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (H i j l) (mul_nonneg (hm j) (hm l))) (hm i)
  have he : triple m F = (∑ i, m i) * energy m (fun i j => K ⟪x i,x j⟫) := by
    rw [Finset.sum_mul]
    rfl
  rw [cyclic m T, cyclic m F, cyclic m (fun i j l => T j l i),
    cyclic m (fun i j l => F j l i), cyclic m T, cyclic m F, he] at H'
  change triple m T ≤ _
  linarith

end FejesToth.Sharp
