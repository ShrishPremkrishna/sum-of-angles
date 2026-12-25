import AngleSum.Sharp.Step
import Mathlib.Analysis.Real.Pi.Bounds

/-! Positivity of kernels on [0,1]. `Dominates S F N` says that the functions F are inner products with
fixed vectors, in the space of the kernel S, whose Gram matrix is at most N. This is shown for smooth
functions by an induction over the points, a function S(·,e) can always be added, and from it a matrix
condition gives the positivity of S plus a quadratic form in the functions. -/
noncomputable section
namespace FejesToth.Sharp
open FejesToth.Angles Real
open AllMeasures (add scale outer)

variable {κ : Type} [Fintype κ]

def Dominates (s : Set ℝ) (S : ℝ → ℝ → ℝ) (F : κ → ℝ → ℝ) (N : κ → κ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : ι → ℝ), (∀ i, b i ∈ s) → ∀ (m : ι → ℝ) (a : κ → ℝ),
    2*∑ k, a k*∑ i, m i*F k (b i) ≤ energy m (fun i j => S (b i) (b j)) + ∑ k, ∑ l, a k*a l*N k l

/-- Add the function S(·,e). -/
theorem Dominates.section {s : Set ℝ} {S : ℝ → ℝ → ℝ} {F : κ → ℝ → ℝ} {N : κ → κ → ℝ}
    (h : Dominates s S F N) (hS : ∀ b c, S b c = S c b) {e : ℝ} (he : e ∈ s) :
    Dominates (κ := Option κ) s S (fun k => k.elim (fun b => S b e) F)
      (fun k l => k.elim (l.elim (S e e) (fun l => F l e)) (fun k => l.elim (F k e) (N k))) := by
  intro ι _ b hb m a
  have hh := h (ι := Option ι) (fun i => i.elim e b) (by rintro (_|i); exacts [he,hb i])
    (fun i => i.elim (-a none) m) (fun k => a (some k))
  simp only [energy, Fintype.sum_option, Option.elim] at hh ⊢
  have e1 : ∑ i, m i*(-a none)*S (b i) e = -(a none*∑ i, m i*S (b i) e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, -a none*m i*S e (b i) = -(a none*∑ i, m i*S (b i) e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hS e]; ring
  have e3 : ∑ k, a (some k)*(-a none*F k e+∑ i, m i*F k (b i)) =
      -(a none*∑ k, a (some k)*F k e) + ∑ k, a (some k)*∑ i, m i*F k (b i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e4 : ∑ k, a none*a (some k)*F k e = a none*∑ k, a (some k)*F k e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e5 : ∑ k, a (some k)*a none*F k e = a none*∑ k, a (some k)*F k e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [Finset.sum_add_distrib, e1, e2, e3, e4, e5] at hh ⊢
  linarith

/-- S plus a quadratic form in functions H, some of which are the F, is positive if a matrix is. -/
theorem Dominates.positive {S : ℝ → ℝ → ℝ} {F : κ → ℝ → ℝ} {N : κ → κ → ℝ}
    (h : Dominates (Set.Icc 0 1) S F N) (hS : ∀ b c, S b c = S c b) {κ' : Type} [Fintype κ']
    (H : κ' → ℝ → ℝ) (r : κ → κ') (hr : ∀ k, H (r k) = F k) (M : κ' → κ' → ℝ)
    (hM : ∀ k l, M k l = M l k) {α : ℝ} (hα : 0 ≤ α)
    (cond : ∀ v : κ' → ℝ, ∃ a : κ → ℝ, 0 ≤ α*(2*∑ k, a k*v (r k)-∑ k, ∑ l, a k*a l*N k l) +
      ∑ k, ∑ l, v k*v l*M k l) :
    On (fun b c => α*S b c + ∑ k, ∑ l, M k l*(H k b*H l c)) := by
  intro ι _ b hb
  refine psd_iff.mpr ⟨fun i j => ?_, fun m => ?_⟩
  · dsimp only
    rw [hS, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hM]; ring
  · let v := fun k => ∑ i, m i*H k (b i)
    obtain ⟨a,ha⟩ := cond v
    have hh := h b hb m a
    simp only [← hr] at hh
    change 2*∑ k, a k*v (r k) ≤ _ at hh
    have e : ∑ i, ∑ j, m i*m j*(α*S (b i) (b j)+∑ k, ∑ l, M k l*(H k (b i)*H l (b j))) =
        α*energy m (fun i j => S (b i) (b j)) + ∑ k, ∑ l, v k*v l*M k l := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [energy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · have e1 (k l : κ') : v k*v l*M k l = ∑ i, ∑ j, m i*m j*(M k l*(H k (b i)*H l (b j))) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp only [e1, Finset.mul_sum]
        exact (calc _ = ∑ k, ∑ i, ∑ l, ∑ j, m i*m j*(M k l*(H k (b i)*H l (b j))) :=
                Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = ∑ i, ∑ k, ∑ l, ∑ j, m i*m j*(M k l*(H k (b i)*H l (b j))) := Finset.sum_comm
            _ = ∑ i, ∑ k, ∑ j, ∑ l, m i*m j*(M k l*(H k (b i)*H l (b j))) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm).symm
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hh hα]

/-! Smooth functions on [0,1/2], with the kernel min. -/

private theorem estimate {ι : Type} (Φ φ P : ℝ → ℝ) (h1 : ∀ t, HasDerivAt Φ (φ t) t)
    (h2 : ∀ t, HasDerivAt P (φ t^2) t) (h3 : Φ 0 = 0) (h4 : P 0 = 0)
    (s : Finset ι) (x m : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (c t : ℝ) (ht : 0 ≤ t) (hu : ∀ i ∈ s, x i ≤ t) :
    2*(∑ i ∈ s, m i*(c*x i+Φ (x i))) ≤
      (∑ i ∈ s, ∑ j ∈ s, m i*m j*min (x i) (x j)) + (c^2*t+2*c*Φ t+P t) := by
  classical
  have mono (c : ℝ) : Monotone (fun t => c^2*t+2*c*Φ t+P t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => (c+φ t)^2)
    · intro x
      refine ((((hasDerivAt_id' x).const_mul (c^2)).fun_add ((h1 x).const_mul (2*c))).fun_add
        (h2 x)).congr_deriv ?_
      ring
    · exact fun t => sq_nonneg _
  induction s using Finset.induction_on_max_value x generalizing c t with
  | empty => simpa [h3,h4] using mono c ht
  | insert k s hk hs ih =>
    have hi := ih (c - m k) (x k) (hx k) hs
    have hc := mono c (hu k (Finset.mem_insert_self _ _))
    have hrow : (∑ j ∈ s, m k * m j * min (x k) (x j)) = m k * ∑ j ∈ s, m j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_right (hs j hj), mul_assoc]
    have hcol : (∑ i ∈ s, m i * m k * min (x i) (x k)) = m k * ∑ i ∈ s, m i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (hs i hi)]; ring
    have hl (c : ℝ) : (∑ i ∈ s, m i*(c*x i+Φ (x i))) =
        c*(∑ i ∈ s, m i*x i) + ∑ i ∈ s, m i*Φ (x i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Finset.sum_insert hk, min_self, Finset.sum_add_distrib, hrow, hcol, hl] at hi ⊢
    dsimp only at hc
    linarith only [hi,hc]

theorem smooth (φ φ' : κ → ℝ → ℝ) (N : κ → κ → ℝ → ℝ) (h1 : ∀ k t, HasDerivAt (φ k) (φ' k t) t)
    (h2 : ∀ k l t, HasDerivAt (N k l) (φ' k t*φ' l t) t) (h3 : ∀ k, φ k 0 = 0)
    (h4 : ∀ k l, N k l 0 = 0) :
    Dominates (Set.Icc 0 (1/2)) min φ (fun k l => N k l (1/2)) := by
  intro ι _ b hb m a
  have hh := estimate (fun t => ∑ k, a k*φ k t) (fun t => ∑ k, a k*φ' k t)
    (fun t => ∑ k, ∑ l, a k*a l*N k l t)
    (fun t => HasDerivAt.fun_sum fun k _ => (h1 k t).const_mul (a k))
    (fun t => (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
      (h2 k l t).const_mul (a k*a l)).congr_deriv (by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring))
    (by simp [h3]) (by simp [h4]) Finset.univ b m (fun i => (hb i).1) 0 (1/2) (by norm_num)
    (fun i _ => (hb i).2)
  have e : ∑ i, m i*∑ k, a k*φ k (b i) = ∑ k, a k*∑ i, m i*φ k (b i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  simpa [energy, e] using hh

end FejesToth.Sharp
