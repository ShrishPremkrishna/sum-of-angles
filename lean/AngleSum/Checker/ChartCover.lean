import AngleSum.Checker.ChartReal

/-! Barycentric coverage, including zero masses and the overlap of charts 0–2. -/
noncomputable section
namespace FejesToth.Charts
open Real

theorem splitMass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (a+b)*(1-t) = a ∧ (a+b)*t = b := by
  by_cases h : a + b = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
  have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have e := mul_div_cancel₀ b h
  refine ⟨b/(a+b), ⟨div_nonneg hb hp.le, (div_le_one hp).2 (by linarith)⟩, ?_, e⟩
  rw [mul_sub, e]
  ring

theorem splitSq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (a+b)*(1-t^2) = a ∧ (a+b)*t^2 = b := by
  obtain ⟨t, ⟨ht, ht'⟩, e, e'⟩ := splitMass ha hb
  exact ⟨√t, ⟨sqrt_nonneg _, sqrt_le_one.mpr ht'⟩,
    by rwa [sq_sqrt ht], by rwa [sq_sqrt ht]⟩

/-- The coordinate match includes all three absolute-value choices. -/
def Matches (i : ℕ) (x y z a b c : ℝ) (neg : Bool) : Prop :=
  i < 7 ∧ domain i x y z ∧ (i == 3) = neg ∧
  (params i x y z).a = a ∧ (params i x y z).b = b ∧ (params i x y z).c = c ∧
  (if i ≥ 4 then -(1-b-c) else 1-b-c) = |1-b-c| ∧
  (if i ≥ 5 then -(1-a-c) else 1-a-c) = |1-a-c| ∧
  (if i ≥ 6 then -(1-a-b) else 1-a-b) = |1-a-b|

def Covered (a b c : ℝ) (neg : Bool) := ∃ i x y z, Matches i x y z a b c neg

theorem firstRegion {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hbc' : b+c ≤ 1) : Covered a b c false := by
  let L := c-b
  let O := 1-b-c
  let M := 2*(b-a)
  let D := 2*a
  let x := O+(M+D)
  have ho : 0 ≤ O := by unfold O; linarith
  have hm : 0 ≤ M := by unfold M; linarith
  have hd : 0 ≤ D := by unfold D; linarith
  have hx : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold x O M D; linarith, by unfold x O M D; linarith⟩
  have hl : 1-x = L := by unfold x L O M D; ring
  obtain ⟨y,hy,_,hy'⟩ := splitMass ho (add_nonneg hm hd)
  obtain ⟨z,hz,hz₁,hz₂⟩ := splitMass hm hd
  change x*y = M+D at hy'
  have ea : x*y*z = 2*a := by rw [hy']; exact hz₂
  have eb : x*y*(1-z) = 2*(b-a) := by rw [hy']; exact hz₁
  have ec : 1-x = c-b := hl
  have e₁ := abs_of_nonneg (show 0 ≤ 1-b-c by linarith)
  have e₂ := abs_of_nonneg (show 0 ≤ 1-a-c by linarith)
  have e₃ := abs_of_nonneg (show 0 ≤ 1-a-b by linarith)
  by_cases hy₀ : y ≤ 3/4
  · refine ⟨0,x,y,z,by decide,⟨hx,hy,hz,fun _ => hy₀,by simp⟩,rfl,?_⟩
    norm_num [params, e₁, e₂, e₃]
    constructor <;> [linarith; constructor <;> linarith]
  by_cases hz₀ : 1/4 ≤ z
  · refine ⟨1,x,y,z,by decide,⟨hx,hy,hz,by simp,fun _ => ⟨le_of_not_ge hy₀,hz₀⟩⟩,rfl,?_⟩
    norm_num [params, e₁, e₂, e₃]
    constructor <;> [linarith; constructor <;> linarith]
  have hv : 0 ≤ 1-y*(1-z) := by nlinarith [hy.2,hy.1,hz.1]
  let v := √(1-y*(1-z))
  have ev : v^2 = 1-y*(1-z) := sq_sqrt hv
  have hv' : v ≤ 3/4 := by
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hy₀)) (sub_pos.mpr (lt_of_not_ge hz₀))]
  obtain ⟨t,ht,_,ht'⟩ := splitMass ho hd
  have ex : x*v^2 = O+D := by rw [ev]; change x*y*(1-z) = M at eb; unfold x at *; linarith
  have ea' : x*v^2*t = 2*a := by rw [ex]; exact ht'
  have eb' : x*(1-v^2) = 2*(b-a) := by rw [ev]; linarith
  refine ⟨2,x,v,t,by decide,⟨hx,⟨sqrt_nonneg _,by linarith⟩,ht,fun _ => hv',by simp⟩,rfl,?_⟩
  norm_num [params, e₁, e₂, e₃]
  constructor <;> [linarith; constructor <;> linarith]

/-- The sign of the shortest similarity is encoded by neg. The only
extra constraint after ordering is the longest side's triangle inequality. -/
theorem cover {a b c : ℝ} {neg : Bool} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) (ht : b+c ≤ 1 + (if neg then -a else a)) :
    Covered a b c neg := by
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht
  · by_cases h₁ : b+c ≤ 1
    · exact firstRegion ha hab hbc h₁
    have e₁ := abs_of_nonpos (show 1-b-c ≤ 0 by linarith)
    have hd : 0 ≤ 2*(1+a-b-c) := by linarith
    by_cases h₂ : a+c ≤ 1
    · have e₂ := abs_of_nonneg (show 0 ≤ 1-a-c by linarith)
      have e₃ := abs_of_nonneg (show 0 ≤ 1-a-b by linarith)
      have hm : 0 ≤ 2*(1-a-c) := by linarith
      have hu : 0 ≤ 3*(b+c-1) := by linarith
      obtain ⟨y,hy,ey,ed⟩ := splitSq (add_nonneg hm hu) hd
      obtain ⟨z,hz,em,eu⟩ := splitMass hm hu
      generalize ex : 2*(1-a-c)+3*(b+c-1)+2*(1+a-b-c) = x at ey ed
      rw [← ey] at em eu
      refine ⟨4,x,y,z,by decide,⟨⟨by linarith,by linarith⟩,hy,hz,by simp,by simp⟩,rfl,?_⟩
      norm_num [params,e₁,e₂,e₃]
      refine ⟨?_,?_,?_⟩ <;> linarith only [em,eu,ed,ex]
    have e₂ := abs_of_nonpos (show 1-a-c ≤ 0 by linarith)
    have hu : 0 ≤ 3*(b-a) := by linarith
    obtain ⟨y,hy,eu,ed⟩ := splitSq hu hd
    generalize ex : 3*(b-a)+2*(1+a-b-c) = t at eu ed
    by_cases h₃ : a+b ≤ 1
    · have e₃ := abs_of_nonneg (show 0 ≤ 1-a-b by linarith)
      obtain ⟨z,hz,el,ev⟩ := splitMass (show 0 ≤ 1-a-b by linarith)
        (show 0 ≤ 2*(a+c-1) by linarith)
      rw [show 1-a-b+2*(a+c-1) = 1-t by linarith] at el ev
      refine ⟨5,t,y,z,by decide,⟨⟨by linarith,by linarith⟩,hy,hz,by simp,by simp⟩,rfl,?_⟩
      norm_num [params,e₁,e₂,e₃]
      refine ⟨?_,?_,?_⟩ <;> linarith only [el,ev,eu,ed,ex]
    have e₃ := abs_of_nonpos (show 1-a-b ≤ 0 by linarith)
    obtain ⟨z,hz,ev,et⟩ := splitMass (show 0 ≤ 2*(c-b) by linarith)
      (show 0 ≤ t by linarith)
    generalize ex' : 2*(c-b)+t = x at ev et
    rw [← et] at eu ed
    refine ⟨6,x,y,z,by decide,⟨⟨by linarith,by linarith⟩,hy,hz,by simp,by simp⟩,rfl,?_⟩
    norm_num [params,e₁,e₂,e₃]
    refine ⟨?_,?_,?_⟩ <;> linarith only [ev,eu,ed,ex,ex']
  · have e₁ := abs_of_nonneg (show 0 ≤ 1-b-c by linarith)
    have e₂ := abs_of_nonneg (show 0 ≤ 1-a-c by linarith)
    have e₃ := abs_of_nonneg (show 0 ≤ 1-a-b by linarith)
    have hm : 0 ≤ 2*(b-a) := by linarith
    have hw : 0 ≤ 3*a := by linarith
    obtain ⟨y,hy,ey,eo⟩ := splitSq (add_nonneg hm hw) (show 0 ≤ 1-a-b-c by linarith)
    obtain ⟨z,hz,em,ew⟩ := splitMass hm hw
    generalize ex : 2*(b-a)+3*a+(1-a-b-c) = x at ey eo
    rw [← ey] at em ew
    refine ⟨3,x,y,z,by decide,⟨⟨by linarith,by linarith⟩,hy,hz,by simp,by simp⟩,rfl,?_⟩
    norm_num [params,e₁,e₂,e₃]
    refine ⟨?_,?_,?_⟩ <;> linarith only [em,ew,ex]

end FejesToth.Charts
