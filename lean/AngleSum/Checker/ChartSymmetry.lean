import AngleSum.Checker.ChartAngles

/-! Reduction to an ordered triangle. Zeros of the adjacent dot products
and parallel pairs are included, with the totalized quotient of ThreeLine. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem K_le {x : ℝ} : K x ≤ 1 :=
  (div_le_one hpos).mpr (arcsin_le_pi_div_two _)

theorem K_nonneg {x : ℝ} : 0 ≤ K x :=
  div_nonneg (arcsin_nonneg.mpr (abs_nonneg _)) hpos.le

theorem K_mono {x y : ℝ} (hxy : |x| ≤ |y|) : K x ≤ K y :=
  div_le_div_of_nonneg_right (arcsin_le_arcsin hxy) hpos.le

theorem K_zero : K 0 = 0 := by simp [K]

theorem K_one : K 1 = 1 := by
  rw [K, abs_one, arcsin_one]
  exact div_self hpos.ne'

theorem C_zero {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) : C 0 b = 0 := by
  simp [C,S₀,P,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hb')]

theorem kernel_symm (b c r : ℝ) : kernel b c r = kernel c b r := by
  have e : S₀ b c = S₀ c b := by rw [S₀,S₀,abs_sub_comm]
  have e' : P b c = P c b := by rw [P,P,sub_right_comm]
  unfold kernel B C
  rw [e,e']
  ring

theorem pivot_symm (x y z : ℝ) :
    FejesToth.pivot x y z = FejesToth.pivot x z y := by
  unfold FejesToth.pivot projection
  rw [kernel_symm, mul_comm y z, mul_comm (√(1-y^2))]

theorem pivot_even {x y z : ℝ} (e : y*z = 0) :
    FejesToth.pivot (-x) y z = FejesToth.pivot x y z := by
  have ec : C (K y) (K z) = 0 := by
    rcases mul_eq_zero.mp e with rfl|rfl
    · rw [K_zero]; exact C_zero K_nonneg K_le
    · rw [K_zero,C,S₀,P,sub_zero,sub_zero,abs_of_nonneg K_nonneg,
        abs_of_nonneg (sub_nonneg.mpr K_le),sub_self,zero_div]
  simp [FejesToth.pivot,projection,kernel,e,ec,neg_div,arcsin_neg]

theorem pivot_congr {x y z X Y Z : ℝ} (ex : |x| = |X|) (ey : |y| = |Y|)
    (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) :
    FejesToth.pivot x y z = FejesToth.pivot X Y Z := by
  have ep : |y*z| = |Y*Z| := by rw [abs_mul,abs_mul,ey,ez]
  have ey' : y^2 = Y^2 := by rw [← sq_abs y,ey,sq_abs]
  have ez' : z^2 = Z^2 := by rw [← sq_abs z,ez,sq_abs]
  by_cases h : y*z = 0
  · have h' : Y*Z = 0 := abs_eq_zero.mp (by rw [← ep,h,abs_zero])
    have ht : FejesToth.pivot x y z = FejesToth.pivot x Y Z := by
      simp only [FejesToth.pivot,projection,K,ey,ez,ey',ez',h,h']
    rw [ht]
    rcases abs_eq_abs.mp ex with ee|ee
    · rw [ee]
    · rw [ee,pivot_even h']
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
  simp only [FejesToth.pivot,hp,K,ey,ez]

def Good (x y z : ℝ) := FejesToth.pivot x y z + FejesToth.pivot y z x +
  FejesToth.pivot z x y ≤ J (K x) + J (K y) + J (K z)

theorem good_congr {x y z X Y Z : ℝ} (ex : |x| = |X|) (ey : |y| = |Y|)
    (ez : |z| = |Z|) (e : x*y*z = X*Y*Z) (h : Good X Y Z) : Good x y z := by
  unfold Good at *
  rw [pivot_congr ex ey ez e,pivot_congr ey ez ex (by linarith),
    pivot_congr ez ex ey (by linarith)]
  simpa only [K,ex,ey,ez] using h

theorem kernel_normal (b c r : ℝ) (hr : |r| ≤ 1) :
    let t := arcsin r/h
    kernel b c r =
      (1-r^2)*(u b*u c) + r^2*(1/2+1/2*(S₀ b c+P b c)-3/10*(D b+D c))
      + lam*l b*l c*(|t|-r^2) + C b c*(3/4*r+1/4*t) := by
  have eq : Q |arcsin r/h| = r^2 := by
    have he : h * |arcsin r/h| = |arcsin r| := by
      rw [abs_div,abs_of_pos hpos,mul_div_cancel₀ _ hpos.ne']
    rw [Q,he]
    rcases le_total 0 (arcsin r) with ht|ht
    · rw [abs_of_nonneg ht,sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
    · rw [abs_of_nonpos ht,sin_neg,neg_sq,sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
  have ej : J |arcsin r/h| = r^2 + lam*(|arcsin r/h|-r^2) := by rw [J,D,eq]
  dsimp only [kernel]
  rw [ej]
  unfold B u l w f
  ring

theorem D_one : D 1 = 0 := by norm_num [D,Q,h,sin_pi_div_two]

theorem J_one : J 1 = 1 := by norm_num [J,D_one,Q,h,sin_pi_div_two]

theorem kernel_parallel (b r : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    kernel b 1 r = u b := by
  have es : S₀ b 1 = w b := by
    rw [S₀,abs_of_nonpos (sub_nonpos.mpr hb'),show 1 - -(b-1) = b by ring]
  have ep : P b 1 = w b := by rw [P,show 1-b-1 = -b by ring,abs_neg,abs_of_nonneg hb]
  simp only [kernel,B,C,es,ep,u,l,w,D_one,J_one]
  ring

theorem kernel_unit (b : ℝ) : kernel b b 1 = 1-f*D b := by
  rw [kernel_normal b b 1 (by simp), arcsin_one, show π/2/h = 1 from div_self hpos.ne',
    abs_one,C,S₀,sub_self,abs_zero,sub_zero,w,J_one,D_one]
  unfold f
  ring

theorem parallel {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : Good x x 1 := by
  unfold Good
  rw [pivot_symm x 1 x]
  unfold FejesToth.pivot
  rw [K_one,J_one,kernel_parallel _ _ K_nonneg K_le]
  by_cases ex : x = 1
  · rw [ex,K_one,kernel_parallel _ _ (by norm_num) le_rfl]
    norm_num [u,J_one,D_one]
  have hp : 0 < 1-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx' ex)) (show 0 < 1+x by linarith)]
  have ep : projection 1 x x = 1 := by
    rw [projection, ite_eq_right (not_lt_of_ge (mul_self_nonneg _)),← sq, ← sq,
      sq_sqrt hp.le,div_self hp.ne']
  rw [ep,kernel_unit]
  unfold u
  linarith


theorem reduction (ordered : ∀ x y z : ℝ, |x| ≤ y → y ≤ z → z < 1 →
    0 ≤ gram x y z → Good x y z) : I := by
  have step (x y z : ℝ) (hxy : |x| ≤ |y|) (hyz : |y| ≤ |z|) (hz : |z| ≤ 1)
      (hg : 0 ≤ gram x y z) : Good x y z := by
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
    apply good_congr hx (abs_abs _).symm (abs_abs _).symm ep
    rcases hz.eq_or_lt with rfl'|lt
    · rw [rfl'] at eg ⊢
      unfold gram at eg
      have e : X = |y| := by nlinarith [sq_nonneg (X-|y|)]
      rw [e]
      exact parallel (abs_nonneg _) (hyz.trans hz)
    · exact ordered _ _ _ (hx ▸ hxy) hyz lt eg
  intro x y z hx hy hz hg
  have cyc (a b c : ℝ) (e : Good b c a) : Good a b c := by unfold Good at *; linarith
  have rev (a b c : ℝ) (e : Good a c b) : Good a b c := by
    unfold Good at *
    rw [pivot_symm a,pivot_symm b,pivot_symm c]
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

end FejesToth.Charts
