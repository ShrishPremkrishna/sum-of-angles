import AngleSum.Checker.RootCoefficients

namespace Enclosure
open Trial Real
noncomputable section

def rootTest (r m w : ℕ) (inv : Bool) : Bool :=
  r < m && w*w ≤ radicand m inv && radicand m inv < (w+1)^2

def rootTail (r m w : ℕ) := (w+1)*r^5 / (m^4*(m-r))+1

theorem root_eq (s : T) (inv : Bool) :
    root s inv =
      let m := (center s).toNat
      let w := newton (radicand m inv) 14
      let d := binEntry w m inv
      poly s (d 0) (d 1) (d 2) (d 3) (d 4)
        (rootTail (radius s) m w) (rootTest (radius s) m w inv) := by
  simp only [root, radicand, binEntry, falling, rootTest, rootTail, twice, Nat.cast_zero,
    mul_zero, sub_zero, one_mul, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rfl

theorem root_poly {s : T} {u : Fn} (hs : Models s u) (inv : Bool) (w : ℕ) :
    let m := (center s).toNat
    let d := binEntry w m inv
    Models (poly s (d 0) (d 1) (d 2) (d 3) (d 4)
      (rootTail (radius s) m w) (rootTest (radius s) m w inv))
      (fun p => (u p)^(alpha inv)) := by
  let m := (center s).toNat
  let r := radius s
  let x := (m : ℝ) / F
  have data (test : rootTest r m w inv = true) :
      r < m ∧ w*w ≤ radicand m inv ∧ radicand m inv < (w+1)^2 := by
    simpa [rootTest, and_assoc] using test
  apply poly_rule (c := rootCoef (alpha inv) x) (d := binEntry w m inv) hs
  · intro test j _
    obtain ⟨hr, h₁, h₂⟩ := data test
    exact binEntry_model (Nat.zero_lt_of_lt hr) h₁ h₂ j
  · intro test ok
    obtain ⟨hr, h₁, h₂⟩ := data test
    have hm := Nat.zero_lt_of_lt hr
    have pos : 0 ≤ center s := by unfold m at hm; omega
    have em : mid s = x := by
      unfold mid x m
      rw [← Int.cast_natCast (R := ℝ) (center s).toNat, Int.toNat_of_nonneg pos]
    have hlt : rad s < x := by
      apply (div_lt_div_iff_of_pos_right Fpos).mpr
      exact_mod_cast hr
    have he := root_remainder (alpha_bound inv) (hs.radius ok) hlt
    have eq : (fun p => (x + (u - const (mid s)) p)^(alpha inv)) =
        (fun p => (u p)^(alpha inv)) := by
      ext p
      simp [const, em]
    rw [eq] at he
    exact he.mono (tail_bound hr (bracket hm h₁ h₂).2)

theorem Models.root {s : T} {u : Fn} (hs : Models s u) (inv : Bool) :
    Models (Trial.root s inv) (fun p => (u p)^(alpha inv)) := by
  rw [root_eq]
  exact root_poly hs inv _

theorem Models.sqrt {s : T} {u : Fn} (hs : Models s u) :
    Models (Trial.root s false) (fun p => √(u p)) := by
  simpa only [alpha, Bool.false_eq_true, ite_false, Real.sqrt_eq_rpow] using hs.root false

theorem Models.invSqrt {s : T} {u : Fn} (hs : Models s u) :
    Models (Trial.root s true) (fun p => (√(u p))⁻¹) := by
  have e (x : ℝ) : x^alpha true = (√x)⁻¹ := by
    simp only [alpha, ite_true, Real.rpow_neg_eq_inv_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  simpa only [e] using hs.root true

end
end Enclosure
