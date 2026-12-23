import AngleSum.Checker.Variables

/-! Geometric majorants for post-composition with an analytic function. -/
namespace Enclosure
open Trial Filter Topology Finset
noncomputable section

theorem Bound.pow {v : Fn} {q : ℝ} (h : Bound v q) (n : ℕ) :
    Bound (v^n) (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa [show mon 0 0 0 = (1 : Fn) by ext; simp [mon]] using monomial 0 0 0
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

def horner (u : Fn) (c : ℕ → ℝ) :=
  const (c 0) + u*(const (c 1) + u*(const (c 2) + u*(const (c 3) + u*const (c 4))))

theorem horner_eval (u : Fn) (c : ℕ → ℝ) (p : Pt) :
    horner u c p = ∑ j ∈ range 5, c j * (u p)^j := by
  simp only [horner, const, Pi.mul_apply, Pi.add_apply, sum_range_succ, sum_range_zero]
  ring

theorem majorant {v u : Fn} {c : ℕ → ℝ} {q A r : ℝ}
    (hu : Bound u q) (hr : 0 ≤ r) (hlt : r < 1)
    (hs : ∀ p, cube p → HasSum (fun j => c j * u p ^ j) (v p))
    (hm : ∀ n : ℕ, |c (n+5)| * q^(n+5) ≤ A*r^n) :
    Bound (v - horner u c) (A * (1-r)⁻¹) := by
  let f := fun n : ℕ => (c (n+5)) • u^(n+5)
  have hb : ∀ n, Bound (f n) (A*r^n) :=
    fun n => ((hu.pow (n+5)).smul (c (n+5))).mono (hm n)
  have hl := (hasSum_geometric_of_lt_one hr hlt).mul_left A
  refine Bound.limit (seq := fun n => ∑ j ∈ range n, f j)
    (r := fun n => ∑ j ∈ range n, A*r^j) (fun n => Bound.sum _ fun i _ => hb i) ?_
    hl.tendsto_sum_nat
  intro p hp
  have e (n : ℕ) : (∑ j ∈ range n, f j) p =
      (∑ j ∈ range (5+n), c j * u p ^ j) - horner u c p := by
    rw [sum_range_add, horner_eval, add_sub_cancel_left, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [f, add_comm i 5]
  simp_rw [e]
  exact ((hs p hp).tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n 5) tendsto_id)).sub tendsto_const_nhds

def quartic (s : T) (d : ℕ → T) : T :=
  let t := recenter s
  d 0 + t*(d 1 + t*(d 2 + t*(d 3 + t*d 4)))

theorem quartic_model {s : T} {u : Fn} {d : ℕ → T} {c : ℕ → ℝ}
    (hs : Models s u) (hd : ∀ j, j ≤ 4 → Models (d j) (const (c j))) :
    Models (quartic s d) (horner (u - const (mid s)) c) :=
  (hd 0 (by decide)).add (hs.recenter.mul ((hd 1 (by decide)).add
    (hs.recenter.mul ((hd 2 (by decide)).add (hs.recenter.mul
      ((hd 3 (by decide)).add (hs.recenter.mul (hd 4 (by decide)))))))))

theorem poly_rule {s : T} {u v : Fn} {d : ℕ → T} {c : ℕ → ℝ}
    {tail : ℕ} {test : Bool} (hs : Models s u)
    (hd : test = true → ∀ j, j ≤ 4 → Models (d j) (const (c j)))
    (ht : test = true → s.ok = true →
      Bound (v - horner (u - const (mid s)) c) ((tail : ℝ)/F)) :
    Models (poly s (d 0) (d 1) (d 2) (d 3) (d 4) tail test) v := by
  intro h
  have hh : (quartic s d).ok && test := h
  obtain ⟨hq, htest⟩ := Bool.and_eq_true_iff.mp hh
  have hsok : s.ok = true := by
    have secondOk (a b : T) (g : (a+b).ok = true) : b.ok = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g).1).2
    have m (a b : T) (g : (a*b).ok = true) : a.ok = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g).1).1
    exact m (recenter s) _ (secondOk (d 0) _ hq)
  obtain ⟨a, ha, he⟩ := quartic_model hs (hd htest) hq
  refine ⟨a, ⟨ha.word, ha.tight⟩, ?_⟩
  have ho := he.add ((ht htest hsok).smul F)
  rw [abs_of_pos Fpos, mul_div_cancel₀ _ Fpos.ne', smul_sub, add_comm (_ - _),
    sub_add_sub_cancel] at ho
  change Bound _ (↑((quartic s d).e + tail : ℕ) : ℝ)
  rw [Nat.cast_add]
  exact ho

end
end Enclosure
