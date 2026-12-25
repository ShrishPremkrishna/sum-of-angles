import AngleSum.Sharp.Gram
import AngleSum.Bent.Integrals

/-! `Sharp.smooth` for functions that are smooth on [0,1/2] only, with the Gram matrix as integrals. -/
noncomputable section
namespace FejesToth.Bent
open Real intervalIntegral Set Sharp

variable {κ : Type} [Fintype κ]

theorem smooth_on (φ φ' : κ → ℝ → ℝ) (h1 : ∀ k, ∀ t ∈ Icc (0:ℝ) (1/2), HasDerivAt (φ k) (φ' k t) t)
    (hc : ∀ k, ContinuousOn (φ' k) (Icc (0:ℝ) (1/2))) (h3 : ∀ k, φ k 0 = 0) :
    Dominates (Icc 0 (1/2)) min φ (fun k l => ∫ t in (0:ℝ)..1/2, φ' k t*φ' l t) := by
  have h01 : (0:ℝ) ≤ 1/2 := by norm_num
  let g (k : κ) : ℝ → ℝ := IccExtend h01 ((Icc (0:ℝ) (1/2)).domRestrict (φ' k))
  have hg (k : κ) : Continuous (g k) := (continuousOn_iff_continuous_domRestrict.mp (hc k)).Icc_extend'
  have eg (k : κ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : g k t = φ' k t := IccExtend_of_mem h01 _ ht
  have d1 (k : κ) (t : ℝ) : HasDerivAt (fun t => ∫ x in (0:ℝ)..t, g k x) (g k t) t :=
    integral_hasDerivAt_right ((hg k).intervalIntegrable _ _)
      ((hg k).stronglyMeasurableAtFilter _ _) (hg k).continuousAt
  have d2 (k l : κ) (t : ℝ) : HasDerivAt (fun t => ∫ x in (0:ℝ)..t, g k x*g l x) (g k t*g l t) t :=
    integral_hasDerivAt_right (((hg k).mul (hg l)).intervalIntegrable _ _)
      (((hg k).mul (hg l)).stronglyMeasurableAtFilter _ _) ((hg k).mul (hg l)).continuousAt
  have hh : Dominates (Icc (0:ℝ) (1/2)) min (fun k t => ∫ x in (0:ℝ)..t, g k x)
      (fun k l => ∫ x in (0:ℝ)..1/2, g k x*g l x) :=
    @smooth κ _ (fun k t => ∫ x in (0:ℝ)..t, g k x) g (fun k l t => ∫ x in (0:ℝ)..t, g k x*g l x)
      d1 d2 (fun _ => integral_same) (fun _ _ => integral_same)
  intro ι _ b hb m a
  have e1 (k : κ) (i : ι) : ∫ x in (0:ℝ)..b i, g k x = φ k (b i) := by
    have hs {x : ℝ} (hx : x ∈ uIcc 0 (b i)) : x ∈ Icc (0:ℝ) (1/2) := by
      rw [uIcc_of_le (hb i).1] at hx
      exact ⟨hx.1, hx.2.trans (hb i).2⟩
    rw [integral_eq_sub_of_hasDerivAt (f := φ k) (fun x hx => (eg k (hs hx)).symm ▸ h1 k x (hs hx))
      ((hg k).intervalIntegrable _ _), h3, sub_zero]
  have e2 (k l : κ) : ∫ x in (0:ℝ)..1/2, g k x*g l x = ∫ x in (0:ℝ)..1/2, φ' k x*φ' l x :=
    integral_congr fun x hx => by
      have hx' := uIcc_half ▸ hx
      simp only [eg k hx', eg l hx']
  have h2 := hh b hb m a
  simp only [e1, e2] at h2
  exact h2

/-- Integration by parts on [0,1/2] when the product vanishes at both ends. -/
theorem parts {f g f' g' : ℝ → ℝ} (hf : ∀ t ∈ Icc (0:ℝ) (1/2), HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) (1/2), HasDerivAt g (g' t) t) (cf : ContinuousOn f' (Icc (0:ℝ) (1/2)))
    (cg : ContinuousOn g' (Icc (0:ℝ) (1/2))) (h0 : f 0*g 0 = 0) (h1 : f (1/2)*g (1/2) = 0) :
    ∫ t in (0:ℝ)..1/2, f t*g' t = -∫ t in (0:ℝ)..1/2, f' t*g t := by
  rw [integral_mul_deriv_eq_deriv_mul (fun x hx => hf x (uIcc_half ▸ hx))
    (fun x hx => hg x (uIcc_half ▸ hx)) (integrable cf) (integrable cg), h0, h1]
  ring

/-- A Gram matrix may be replaced by a larger one. -/
theorem _root_.FejesToth.Sharp.Dominates.mono {s : Set ℝ} {S : ℝ → ℝ → ℝ} {F : κ → ℝ → ℝ}
    {N N' : κ → κ → ℝ} (h : Dominates s S F N)
    (hN : ∀ a : κ → ℝ, ∑ k, ∑ l, a k*a l*N k l ≤ ∑ k, ∑ l, a k*a l*N' k l) : Dominates s S F N' :=
  fun b hb m a => (h b hb m a).trans (add_le_add le_rfl (hN a))

end FejesToth.Bent
