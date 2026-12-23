import AngleSum.Checker.Enclosure

namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

def zDeg (i : ℕ) := i%21/5
def yDeg (i : ℕ) := i%21%5
def xDeg (i : ℕ) := i/21 - yDeg i - zDeg i
def monoAt (i : ℕ) := mon (xDeg i) (yDeg i) (zDeg i)
def lanes := range 105

theorem active_iff {i : ℕ} (h : i < 105) :
    active i = true ↔ yDeg i + zDeg i ≤ i/21 := by
  have e : (List.range 105).all (fun j => decide
      (active j = true ↔ yDeg j + zDeg j ≤ j/21)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e i (List.mem_range.mpr h))

theorem exponent_sum {i j : ℕ} (hi : i < 105) (hj : j < 105)
    (hai : active i = true) (haj : active j = true) (hk : i+j < 105) :
    active (i+j) = true ∧ xDeg (i+j) = xDeg i + xDeg j ∧
    yDeg (i+j) = yDeg i + yDeg j ∧ zDeg (i+j) = zDeg i + zDeg j := by
  rw [active_iff hi] at hai
  rw [active_iff hj] at haj
  rw [active_iff hk]
  have d : i/21 + j/21 ≤ 4 := by omega
  have e : yDeg i + yDeg j + (zDeg i + zDeg j) ≤ 4 := by omega
  have a (x : ℕ) : x%21 = yDeg x + 5*zDeg x := (Nat.mod_add_div _ 5).symm
  have h0 : i%21 + j%21 < 21 := by rw [a i, a j]; omega
  have h1 := (Nat.div_mod_unique (a := i+j) (d := i/21 + j/21)
    (c := i%21 + j%21) (by decide : 0 < 21)).mpr ⟨by omega, h0⟩
  have h2 := (Nat.div_mod_unique (a := (i+j)%21) (d := zDeg i + zDeg j)
    (c := yDeg i + yDeg j) (by decide : 0 < 5)).mpr
      ⟨by rw [h1.2, a i, a j]; omega, by omega⟩
  change zDeg (i+j) = _ ∧ yDeg (i+j) = _ at h2
  unfold xDeg
  rw [h1.1, h2.1, h2.2]
  omega

theorem monoAt_mul {i j : ℕ} (hi : i < 105) (hj : j < 105)
    (hai : active i = true) (haj : active j = true) (hk : i+j < 105) :
    monoAt (i+j) = monoAt i * monoAt j := by
  obtain ⟨_,hx,hy,hz⟩ := exponent_sum hi hj hai haj hk
  ext p
  simp only [monoAt, mon, Pi.mul_apply, hx, hy, hz, pow_add]
  ring

theorem monoAt_bound (i : ℕ) : Bound (monoAt i) 1 := monomial _ _ _

theorem mass_sum (n : ℕ) (a : Word) : mass n a = ∑ i ∈ range n, a i := by
  induction n generalizing a with
  | zero => simp [mass]
  | succ n ih => rw [mass, sum_range_succ', ih, add_comm]

theorem sumZ_sum (n : ℕ) (a : ZWord) : sumZ n a = ∑ i ∈ range n, a i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ, sum_range_succ, ih]

theorem Bound.sum {ι : Type} (s : Finset ι) {g : ι → Fn} {b : ι → ℝ}
    (h : ∀ i ∈ s, Bound (g i) (b i)) : Bound (∑ i ∈ s, g i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hnot ih =>
    rw [sum_insert hnot, sum_insert hnot]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Bound.atom {v : Fn} (hv : Bound v 1) (x : ℝ) : Bound (x • v) |x| := by
  simpa using hv.smul x

def decodePoly (a : Word) : Fn := ∑ i ∈ lanes, (val a i : ℝ) • monoAt i

theorem mag_cast (a : Word) (i : ℕ) : (magAt a i : ℝ) = |(val a i : ℝ)| := by
  change ((Trial.val a i).natAbs : ℝ) = _
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem decode_bound (a : Word) : Bound (decodePoly a) (mass 105 (magAt a) : ℝ) := by
  rw [mass_sum, Nat.cast_sum]
  apply Bound.sum
  intro i _
  rw [mag_cast]
  exact (monoAt_bound i).atom _

theorem val_inactive {a : Word} (ha : Tight a) {i : ℕ} (hi : i < 105)
    (ho : active i = false) : val a i = 0 := by
  simp [Trial.val, ha.1 _ hi ho, repeatAt, ho]

end
end Enclosure
