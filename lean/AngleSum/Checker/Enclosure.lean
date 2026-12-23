import AngleSum.Checker.Product
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dual tests for the absolute coefficient bound.
A test is a linear functional continuous under pointwise convergence
on the cube. Multiplication can be handled by reweighting the test. -/
namespace Enclosure
open Filter Topology
noncomputable section

abbrev Pt := ℝ × ℝ × ℝ
abbrev Fn := Pt → ℝ
def cube (p : Pt) := |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1
def mon (i j k : ℕ) : Fn := fun p => p.1^i * p.2.1^j * p.2.2^k

structure Probe where
  L : Fn →ₗ[ℝ] ℝ
  seq : ∀ {u : ℕ → Fn} {v : Fn}, (∀ p, cube p → Tendsto (fun n => u n p) atTop (𝓝 (v p))) →
    Tendsto (fun n => L (u n)) atTop (𝓝 (L v))

def Controls (L : Probe) (K : ℝ) :=
  ∀ i j k : ℕ, |L.L (mon i j k)| ≤ K

def Bound (v : Fn) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (L : Probe) (K : ℝ), 0 ≤ K → Controls L K → |L.L v| ≤ K*b

def Probe.weight (L : Probe) (v : Fn) : Probe where
  L := { toFun := fun u => L.L (u*v)
         map_add' := by intros; rw [add_mul, map_add]
         map_smul' := by intros; rw [smul_mul_assoc, map_smul]; rfl }
  seq := by
    intro u w h
    exact L.seq (u := fun n => u n * v) (v := w * v)
      fun p hp => (h p hp).mul tendsto_const_nhds

theorem Probe.weight_mon (L : Probe) (K : ℝ) (h : Controls L K) (a b c : ℕ) :
    Controls (L.weight (mon a b c)) K := by
  intro i j k
  change |L.L (mon i j k * mon a b c)| ≤ K
  have e : mon i j k * mon a b c = mon (i+a) (j+b) (k+c) := by
    ext p
    simp only [mon, Pi.mul_apply, pow_add]
    ring
  rw [e]
  exact h _ _ _

variable {u v : Fn} {a b : ℝ}

theorem Bound.mul (hu : Bound u a) (hv : Bound v b) : Bound (u*v) (a*b) := by
  refine ⟨mul_nonneg hu.1 hv.1, fun L K hK hL => ?_⟩
  have hw : Controls (L.weight v) (K*b) := by
    intro i j k
    change |L.L (mon i j k * v)| ≤ K*b
    rw [mul_comm]
    exact hv.2 _ K hK (L.weight_mon K hL i j k)
  rw [mul_comm a, ← mul_assoc]
  exact hu.2 (L.weight v) _ (mul_nonneg hK hv.1) hw

theorem Bound.mono (hu : Bound u a) (hab : a ≤ b) : Bound u b :=
  ⟨hu.1.trans hab, fun L K hK hL => (hu.2 L K hK hL).trans (mul_le_mul_of_nonneg_left hab hK)⟩

theorem Bound.add (hu : Bound u a) (hv : Bound v b) : Bound (u+v) (a+b) := by
  refine ⟨add_nonneg hu.1 hv.1, fun L K hK hL => ?_⟩
  rw [map_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hu.2 L K hK hL) (hv.2 L K hK hL))

theorem Bound.smul (hu : Bound u a) (r : ℝ) : Bound (r • u) (|r| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) hu.1, fun L K hK hL => ?_⟩
  rw [map_smul, smul_eq_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu.2 L K hK hL) (abs_nonneg _)

theorem Bound.sub (hu : Bound u a) (hv : Bound v b) : Bound (u-v) (a+b) := by
  refine ⟨add_nonneg hu.1 hv.1, fun L K hK hL => ?_⟩
  rw [map_sub, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hu.2 L K hK hL) (hv.2 L K hK hL))

theorem zero : Bound 0 0 := by
  exact ⟨le_rfl, by simp⟩

theorem monomial (i j k : ℕ) : Bound (mon i j k) 1 :=
  ⟨zero_le_one, fun _ _ _ h => by rw [mul_one]; exact h i j k⟩

theorem Bound.limit {seq : ℕ → Fn} {r : ℕ → ℝ}
    (hb : ∀ n, Bound (seq n) (r n))
    (ht : ∀ p, cube p → Tendsto (fun n => seq n p) atTop (𝓝 (v p)))
    (hr : Tendsto r atTop (𝓝 b)) : Bound v b := by
  refine ⟨ge_of_tendsto hr (Eventually.of_forall fun n => (hb n).1), fun L K hK hL => ?_⟩
  exact le_of_tendsto_of_tendsto (L.seq ht).abs (tendsto_const_nhds.mul hr)
    (Eventually.of_forall fun n => (hb n).2 L K hK hL)

end
end Enclosure
