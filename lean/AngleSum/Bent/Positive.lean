import AngleSum.Bent.Gram
import AngleSum.Bent.Mixed2
import AngleSum.Bent.Mixed3

/-! Two positive kernels: S0 and B0 stay positive after a quadratic form in q, s, V and in D, G, U is
taken away. The two rational matrices lie just below the inverse Gram matrices of these functions. -/
noncomputable section
namespace FejesToth.Bent
open FejesToth.Angles Real intervalIntegral Set Sharp

/-! Numbers for the entries, with error at most 10⁻⁹. -/

def symN : Fin 3 → Fin 3 → ℝ := ![![1/6, 636619772368/10^12, 23815131735/10^12],
  ![636619772368/10^12, 2467401100272/10^12, 80642816667/10^12],
  ![23815131735/10^12, 80642816667/10^12, 9388599946/10^12]]
def antN : Fin 4 → Fin 4 → ℝ := ![![1/2, 0, 0, 0],
  ![0, 116850275068/10^12, -1233700550136/10^12, 20905103833/10^12],
  ![0, -1233700550136/10^12, 24674011002723/10^12, -68074703715/10^12],
  ![0, 20905103833/10^12, -68074703715/10^12, 8868444829/10^12]]

theorem W_values : W 1 = L/(53/50) ∧ W 2 = (1/2*(10000/309)+W 1)/(2*(2809/10000)) ∧
    W 3 = (1/2*(10000/309)^2+3*W 2)/(4*(2809/10000)) ∧
    W 4 = (1/2*(10000/309)^3+5*W 3)/(6*(2809/10000)) := by
  have h0 := W_succ 0
  have h1 := W_succ 1
  have h2 := W_succ 2
  norm_num at h0 h1 h2 ⊢
  refine ⟨by rw [W_one], ?_, ?_, ?_⟩ <;> linarith

theorem pi_sq : |π^2-98696044010894/10^13| ≤ 1/10^12 := by
  have h1 := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2
  have h2 := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2
  rw [abs_le]
  constructor
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

theorem near_mul {x y a b e e' : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ e') :
    |x*y-a*b| ≤ |a| * e'+(|b|+e')*e := by
  have h : x*y-a*b = a*(y-b)+(x-a)*y := by ring
  have h1 : |y| ≤ |b|+e' := by
    have := abs_add_le (y-b) b
    rw [sub_add_cancel] at this
    linarith
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul h1 hx (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem sym_near : ∀ k l, |sym k l-symN k l| ≤ 1/10^9 := by
  have hL := L_bounds
  obtain ⟨w1,w2,w3,w4⟩ := W_values
  have h01 : |sym 0 1-636619772368/10^12| ≤ 1/10^9 := by
    have c1 : (2:ℝ)/3.14159265358979323847 ≤ 2/π :=
      div_le_div_of_nonneg_left (by norm_num) pi_pos pi_lt_d20.le
    have c2 : 2/π ≤ (2:ℝ)/3.14159265358979323846 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) pi_gt_d20.le
    rw [sym01, abs_le]
    norm_num at c1 c2 ⊢
    constructor <;> linarith
  have h02 : |sym 0 2-23815131735/10^12| ≤ 1/10^9 := by
    rw [sym02, abs_le]
    norm_num [vom, mom] at hL ⊢
    constructor <;> linarith [hL.1, hL.2]
  have h11 : |sym 1 1-2467401100272/10^12| ≤ 1/10^9 := by
    have h := abs_le.mp pi_sq
    rw [sym11, abs_le]
    norm_num at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h12 : |sym 1 2-80642816667/10^12| ≤ 1/10^9 := by
    have h := near_mul pi_sq I1_bounds
    rw [← sym12, abs_le] at h
    rw [abs_le]
    norm_num [abs_of_pos] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have h22 : |sym 2 2-9388599946/10^12| ≤ 1/10^9 := by
    rw [sym22, w4, w3, w2, w1, abs_le]
    norm_num at hL ⊢
    constructor <;> linarith [hL.1, hL.2]
  intro k l
  fin_cases k <;> fin_cases l
  · change |sym 0 0-1/6| ≤ _; rw [sym00]; norm_num
  · exact h01
  · exact h02
  · change |sym 1 0-_| ≤ _; rw [sym_comm]; exact h01
  · exact h11
  · exact h12
  · change |sym 2 0-_| ≤ _; rw [sym_comm]; exact h02
  · change |sym 2 1-_| ≤ _; rw [sym_comm]; exact h12
  · exact h22

/-- No error in the entries of the constant function. -/
def ones : Fin 4 → ℝ := ![0, 1, 1, 1]

theorem ant_near : ∀ k l, |ant k l-antN k l| ≤ 1/10^9*(ones k*ones l) := by
  have hL := L_bounds
  obtain ⟨w1,w2,w3,w4⟩ := W_values
  have hp := abs_le.mp pi_sq
  have h2 := near_mul pi_sq I2_bounds
  have h3 := near_mul pi_sq I3_bounds
  rw [abs_le] at h2 h3
  norm_num [abs_of_pos] at h2 h3 hp
  have h11 : |ant 1 1-116850275068/10^12| ≤ 1/10^9 := by
    rw [ant11, abs_le]; norm_num; constructor <;> linarith [hp.1, hp.2]
  have h12 : |ant 1 2- -1233700550136/10^12| ≤ 1/10^9 := by
    rw [ant12, abs_le]; norm_num; constructor <;> linarith [hp.1, hp.2]
  have h22 : |ant 2 2-24674011002723/10^12| ≤ 1/10^9 := by
    rw [ant22, abs_le]; norm_num; constructor <;> linarith [hp.1, hp.2]
  have h13 : |ant 1 3-20905103833/10^12| ≤ 1/10^9 := by
    rw [ant13, abs_le]; norm_num; constructor <;> linarith [h2.1, h2.2]
  have h23 : |ant 2 3- -68074703715/10^12| ≤ 1/10^9 := by
    rw [ant23, abs_le]; norm_num; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h33 : |ant 3 3-8868444829/10^12| ≤ 1/10^9 := by
    rw [ant33, w4, w3, w2, w1, abs_le]
    norm_num at hL ⊢
    constructor <;> linarith [hL.1, hL.2]
  have z (k : Fin 4) (e : ant k 0 = antN k 0) : |ant k 0-antN k 0| ≤ 1/10^9*(ones k*ones 0) := by
    rw [e]; simp [ones]
  have z' (k : Fin 4) (e : ant k 0 = antN 0 k) : |ant 0 k-antN 0 k| ≤ 1/10^9*(ones 0*ones k) := by
    rw [ant_comm, e]; simp [ones]
  have e10 : ant 1 0 = 0 := by rw [ant_comm, ant01]
  have e20 : ant 2 0 = 0 := by rw [ant_comm, ant02]
  have e30 : ant 3 0 = 0 := by rw [ant_comm, ant03]
  intro k l
  fin_cases k <;> fin_cases l
  · exact z 0 ant00
  · exact z' 1 e10
  · exact z' 2 e20
  · exact z' 3 e30
  · exact z 1 e10
  · simpa [antN, ones] using h11
  · simpa [antN, ones] using h12
  · simpa [antN, ones] using h13
  · exact z 2 e20
  · have h := h12; rw [ant_comm] at h; simpa [antN, ones] using h
  · simpa [antN, ones] using h22
  · simpa [antN, ones] using h23
  · exact z 3 e30
  · have h := h13; rw [ant_comm] at h; simpa [antN, ones] using h
  · have h := h23; rw [ant_comm] at h; simpa [antN, ones] using h
  · simpa [antN, ones] using h33

/-- Entrywise errors cost a multiple of the unit matrix. -/
theorem near_form {κ : Type} [Fintype κ] {N N' : κ → κ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (e : κ → ℝ)
    (h : ∀ k l, |N k l-N' k l| ≤ ε*(e k*e l)) (a : κ → ℝ) :
    ∑ k, ∑ l, a k*a l*N k l ≤
      ∑ k, ∑ l, a k*a l*N' k l + ε*(Fintype.card κ*∑ k, (e k*a k)^2) := by
  have h1 (k l : κ) : a k*a l*N k l ≤ a k*a l*N' k l+ε*((e k*a k)^2/2+(e l*a l)^2/2) := by
    have e1 : a k*a l*(N k l-N' k l) ≤ |a k| * |a l| * (ε*(e k*e l)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h k l) (by positivity)
    have e2 : |a k| * |a l| * (ε*(e k*e l)) ≤ ε*((e k*a k)^2/2+(e l*a l)^2/2) := by
      have h := mul_nonneg hε (sq_nonneg (e k * |a k| - e l * |a l|))
      have s1 : (e k * |a k|)^2 = (e k*a k)^2 := by rw [mul_pow, sq_abs, mul_pow]
      have s2 : (e l * |a l|)^2 = (e l*a l)^2 := by rw [mul_pow, sq_abs, mul_pow]
      rw [← s1, ← s2]
      linarith
    linarith
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_div]
  ring

/-! From the distance to 1/2 back to [0,1]. -/

theorem V_dist {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : V b = v |b-1/2| := by
  rw [V_eq hb, v, w, sq_abs]
  have hq : 0 ≤ Sharp.q b := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  have e : (2809/10000:ℝ)-(b-1/2)^2 = Sharp.q b+309/10000 := by unfold Sharp.q; ring
  rw [e]
  have h : Sharp.q b+309/10000 ≠ 0 := by linarith
  field_simp
  ring

theorem dist_mem {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : |b-1/2| ∈ Icc (0:ℝ) (1/2) :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩

theorem sym_dominates : Dominates (Icc 0 1) S0 ![Sharp.q, s, V] sym := by
  intro ι _ b hb m a
  have hr : ∀ t ∈ Icc (0:ℝ) (1/2), 1/2-t ∈ Icc (0:ℝ) (1/2) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : Dominates (Icc (0:ℝ) (1/2)) min (fun k t => symFn k (1/2-t))
      (fun k l => ∫ t in (0:ℝ)..1/2, -symFn' k (1/2-t)*(-symFn' l (1/2-t))) :=
    smooth_on (κ := Fin 3) (fun k t => symFn k (1/2-t)) (fun k t => -symFn' k (1/2-t))
    (fun k t ht => ((symFn_deriv k (hr t ht)).scomp t ((hasDerivAt_id' t).const_sub (1/2))).congr_deriv
      (by simp))
    (fun k => ((symFn'_cont k).comp (by fun_prop) hr).neg)
    (fun k => by
      rw [sub_zero]; fin_cases k
      · norm_num [symFn]
      · exact cos_half
      · exact v_half)
  have h := hd (fun i => 1/2-|b i-1/2|) (fun i => hr _ (dist_mem (hb i))) m a
  have e0 (k l : Fin 3) : ∫ t in (0:ℝ)..1/2, -symFn' k (1/2-t)*(-symFn' l (1/2-t)) = sym k l := by
    simp only [neg_mul_neg]
    rw [integral_comp_sub_left (fun x => symFn' k x*symFn' l x) (1/2), sub_self, sub_zero, sym]
  have e1 (b c : ℝ) : min (1/2-|b-1/2|) (1/2-|c-1/2|) = S0 b c := by
    unfold S0
    rcases le_total b (1/2) with h1|h1 <;> rcases le_total c (1/2) with h2|h2 <;>
      simp only [abs_eq_max_neg] <;> grind
  have e2 (i : ι) (k : Fin 3) : symFn k (1/2-(1/2-|b i-1/2|)) = (![Sharp.q,s,V] : Fin 3 → ℝ → ℝ) k (b i) := by
    rw [sub_sub_cancel]
    fin_cases k
    · change 1/4-|b i-1/2|^2 = b i*(1-b i)
      rw [sq_abs]; ring
    · change cos (π*|b i-1/2|) = sin (π*b i)
      rw [← abs_of_pos pi_pos, ← abs_mul, cos_abs, abs_of_pos pi_pos, mul_sub, ← div_eq_mul_one_div,
        cos_sub_pi_div_two]
    · exact (V_dist (hb i)).symm
  simp only [e0, e1, e2] at h
  exact h

theorem ant_dominates : Dominates (Icc 0 1) B1 ![fun b => b-1/2, D, G, U] ant := by
  intro ι _ b hb m a
  have hd : Dominates (Icc (0:ℝ) (1/2)) min antFn ant := smooth_on (κ := Fin 4) antFn antFn' (fun k t ht => antFn_deriv k ht) antFn'_cont
    (fun k => by fin_cases k <;> simp [antFn, u])
  have h := hd (fun i => |b i-1/2|) (fun i => dist_mem (hb i)) (fun i => m i*orient (b i-1/2)) a
  have e1 (b c : ℝ) : orient (b-1/2)*orient (c-1/2)*min |b-1/2| |c-1/2| = B1 b c := by
    unfold B1 orient
    simp only [abs_eq_max_neg]
    split_ifs <;> grind
  have o (x : ℝ) (f : ℝ → ℝ) (hf : ∀ y, f (-y) = -f y) : orient x * f |x| = f x := by
    unfold orient
    split_ifs with h
    · rw [abs_of_neg h, hf]; ring
    · rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have e2 (i : ι) (k : Fin 4) : orient (b i-1/2)*antFn k |b i-1/2| =
      (![fun b => b-1/2, D, G, U] : Fin 4 → ℝ → ℝ) k (b i) := by
    have hD : D (b i) = b i-1/2-sin (π*(b i-1/2))/2 := by
      rw [D_cos, mul_sub, ← div_eq_mul_one_div, sin_sub_pi_div_two]; ring
    have hG : G (b i) = sin (3*π*(b i-1/2))+sin (π*(b i-1/2)) := by
      unfold G
      rw [show 3*π*(b i-1/2) = 3*(π*b i)-π/2-π by ring, sin_sub_pi, sin_sub_pi_div_two,
        mul_sub, ← div_eq_mul_one_div, sin_sub_pi_div_two]
      ring
    fin_cases k
    · exact o _ (fun x => x) (fun y => rfl)
    · change _ = D (b i)
      rw [hD]
      exact o _ (fun x => x-sin (π*x)/2) (fun y => by simp only [mul_neg, sin_neg]; ring)
    · change _ = G (b i)
      rw [hG]
      exact o _ (fun x => sin (3*π*x)+sin (π*x)) (fun y => by simp only [mul_neg, sin_neg]; ring)
    · change _ = U (b i)
      rw [U, V_dist (hb i)]
      change orient (b i-1/2)*(-2 * |b i-1/2| * v |b i-1/2|) = _
      have := o (b i-1/2) (fun x => x) (fun y => rfl)
      linear_combination (-2 * v |b i-1/2|)*this
  have e4 : energy (fun i => m i*orient (b i-1/2)) (fun i j => min |b i-1/2| |b j-1/2|) =
      energy m (fun i j => B1 (b i) (b j)) := by
    unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← e1]
    ring
  rw [e4] at h
  simp only [mul_assoc, e2] at h ⊢
  exact h

end FejesToth.Bent
