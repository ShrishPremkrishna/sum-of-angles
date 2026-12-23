import AngleSum.AllMeasures.Split
import AngleSum.AllMeasures.Geometry
import AngleSum.Bounds.Average

noncomputable section
namespace FejesToth.AllMeasures
open FejesToth.Angles Real Module Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {ι : Type*} [Fintype ι]

def Bound (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) : Prop :=
  ∀ (x : ι → E), (∀ i, ‖x i‖ = 1) → ∀ m : ι → ℝ, (∀ i, 0 ≤ m i) →
    (∑ i, m i)^2 / n ≤ energy m (fun i j => K ⟪x i,x j⟫)

theorem rank_one (m v : ι → ℝ) :
    energy m (fun i j => v i * v j) = (∑ i, m i * v i)^2 := by
  rw [energy,sq,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem energy_add (m : ι → ℝ) (A B : ι → ι → ℝ) :
    energy m (fun i j => A i j + B i j) = energy m A + energy m B := by
  simp only [energy, mul_add, Finset.sum_add_distrib]

theorem shifted (m v : ι → ℝ) (A : ι → ι → ℝ) (n : ℝ)
    (ha : (∑ i, m i*v i)^2/n ≤ energy (fun i => m i*v i) A) :
    0 ≤ energy m (fun i j => v i*v j*(A i j - 1/n)) := by
  apply le_trans (sub_nonneg.mpr ha)
  rw [sq,Finset.sum_mul_sum]
  simp only [energy,Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem odd_positive (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    PSD (fun i j => oddMix s (b i) (b j) ⟪x i,x j⟫ (arcsin ⟪x i,x j⟫/h)) := by
  have hr : PSD (fun i j => ⟪x i,x j⟫) := Matrix.posSemidef_gram ℝ x
  have ht : PSD (fun i j => arcsin ⟪x i,x j⟫/h) := by
    simp only [div_eq_inv_mul]
    exact scale (hr.arcsin fun i j => unit_inner (hx i) (hx j)) (inv_nonneg.mpr h_pos.le)
  have he (p : Endpt) (hf : 0 ≤ p.f) (hu : p.f ≤ 2) (hrho : 0 ≤ p.rho) (hl : p.rho ≤ 1) :
      PSD (fun i j => odd p (b i) (b j) ⟪x i,x j⟫ (arcsin ⟪x i,x j⟫/h)) :=
    prod (odd_psd b hb hf hu) (add (scale hr (sub_nonneg.mpr hl)) (scale ht hrho))
  exact add (scale (he low (by norm_num [low]) (by norm_num [low]) (by norm_num [low])
    (by norm_num [low])) (sub_nonneg.mpr hs.2)) (scale (he high (by norm_num [high])
      (by norm_num [high]) (by norm_num [high]) (by norm_num [high])) hs.1)

variable [FiniteDimensional ℝ E]

theorem projected_bound {n : ℕ} (hn : 0 < n) (hd : finrank ℝ E = n)
    {s F G A H L : ℝ} (v : Valid n s F G A H L)
    (ih : Bound ι E n) (x : ι → E) (hx : ∀ i, ‖x i‖ = 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i, m i)^2 / ((n:ℝ)+1) ≤ energy m (fun i j => interp s (b i) (b j) ⟪x i,x j⟫) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := shifted m (fun i => ell (b i)) _ _ (ih x hx _
    (fun i => mul_nonneg (hm i) (ell_nonneg (hb i))))
  have hq (w : ι → ℝ) : 0 ≤ energy m (fun i j => w i*w j*(⟪x i,x j⟫^2 - 1/n)) := by
    apply shifted
    simpa only [hd, energy] using trace_bound (hd.symm ▸ hn) x hx (fun i => m i*w i)
  have hr : PSD (fun i j => ⟪x i,x j⟫) := Matrix.posSemidef_gram ℝ x
  have hr2 : PSD (fun i j => ⟪x i,x j⟫^2) := by simp only [sq]; exact prod hr hr
  have hB := prod (bracket_psd b hb v.fpos
    (show 0 ≤ (1+F)*8.55 - (2*F*(1+F)+penalty n F G H) by
      unfold penalty; linarith only [v.bracket])) hr2
  have hC := odd_positive b hb x hx v.hs
  have hs : (∑ i, m i)^2 / ((n:ℝ)+1) ≤
      (∑ i, m i * upper F (b i))^2 + (∑ i, m i * (1-upper F (b i)))^2/n := by
    have he : (∑ i, m i * upper F (b i)) + (∑ i, m i * (1-upper F (b i))) = ∑ i, m i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    apply (div_le_iff₀' (by positivity)).mpr
    have hh := tangent (M := ∑ i, m i) hn' (le_refl
      ((∑ i, m i * upper F (b i))^2 + (∑ i, m i * (1-upper F (b i)))^2/n))
    rw [he] at hh
    linarith
  have hh := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hs
    (mul_nonneg (sub_nonneg.mpr v.le) hp)) (mul_nonneg v.pos.le (hq fun i => adj G L (b i))))
    (mul_nonneg v.residual (hq fun i => D (b i)))) ((psd_iff.mp hB).2 m))
    ((psd_iff.mp hC).2 m)
  simp only [add_zero] at hh
  apply hh.trans
  simp only [split_kernel v hn', fun i j => (K_facts (unit_inner (hx i) (hx j))).2.2]
  rw [← rank_one m (fun i => upper F (b i)), ← rank_one m (fun i => 1-upper F (b i))]
  simp only [energy, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq (by unfold remCoef; ring)

end FejesToth.AllMeasures
