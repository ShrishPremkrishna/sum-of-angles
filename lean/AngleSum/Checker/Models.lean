import AngleSum.Checker.RoundedProduct

/-! Dividing both the polynomial and its error by F recovers the
represented real function. Only successful computations need enclosures. -/
namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

def Models (s : T) (u : Fn) : Prop := s.ok = true →
    ∃ a, Encodes s a ∧ Bound ((F : ℝ) • u - decodePoly a) (s.e : ℝ)

theorem Fpos : (0 : ℝ) < F := Nat.cast_pos.mpr (by decide)

theorem Bound.unscale {u : Fn} {e : ℝ} (he : 0 ≤ e)
    (h : Bound ((F : ℝ) • u) ((F : ℝ) * e)) : Bound u e := by
  refine ⟨he, fun L K hk hl => ?_⟩
  have hh := h.2 L K hk hl
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos Fpos,
    mul_left_comm K, mul_le_mul_iff_right₀ Fpos] at hh
  exact hh

theorem error_ceil (n : ℕ) :
    (n : ℝ) + 35 * (↑(F/2 : ℕ) : ℝ) ≤ (F : ℝ) * ↑(n/F+19 : ℕ) := by
  have h : n + 35*(F/2) ≤ F*(n/F+19) := by
    have h₁ := Nat.mod_add_div n F
    have h₂ := Nat.mod_lt n (by decide : 0 < F)
    rw [Nat.mul_add]
    have h₃ : F + 35*(F/2) ≤ F*19 := by decide
    omega
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at h'
  exact h'

variable {s t : T} {u v : Fn}

theorem Models.mul (hu : Models s u) (hv : Models t v) : Models (s*t) (u*v) := by
  intro h
  have hh : s.ok && t.ok := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨a, ha, ea⟩ := hu hs
  obtain ⟨b, hb, eb⟩ := hv ht
  refine ⟨times a b, ha.mul hb h, Bound.unscale (Nat.cast_nonneg _) ?_⟩
  have ua := (decode_bound a).add ea
  rw [add_sub_cancel] at ua
  have error := ((poly_product ha.tight hb.tight).add (ua.mul eb)).add ((decode_bound b).mul ea)
  have e : decodePoly a * decodePoly b - (F : ℝ) • decodePoly (times a b) +
        ((F : ℝ) • u) * ((F : ℝ) • v - decodePoly b) +
        decodePoly b * ((F : ℝ) • u - decodePoly a) =
        (F : ℝ) • ((F : ℝ) • (u*v) - decodePoly (times a b)) := by
    ext p
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e] at error
  apply error.mono
  rw [mul_error ha hb]
  refine le_trans ?_ (error_ceil _)
  simp only [Nat.cast_add, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem Models.add (hu : Models s u) (hv : Models t v) : Models (s+t) (u+v) := by
  intro h
  have hh : s.ok && t.ok := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨a, ha, ea⟩ := hu hs
  obtain ⟨b, hb, eb⟩ := hv ht
  refine ⟨plus a b, ha.add hb h, ?_⟩
  have e : decodePoly (plus a b) = decodePoly a + decodePoly b := by
    unfold decodePoly
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [val_plus ha.tight hb.tight (mem_range.mp hi), Int.cast_add, add_smul]
  change Bound _ (↑(s.e+t.e : ℕ) : ℝ)
  rw [Nat.cast_add, e, smul_add, add_sub_add_comm]
  exact ea.add eb

theorem Models.sub (hu : Models s u) (hv : Models t v) : Models (s-t) (u-v) := by
  intro h
  have hh : s.ok && t.ok := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨a, ha, ea⟩ := hu hs
  obtain ⟨b, hb, eb⟩ := hv ht
  refine ⟨minus a b, ha.sub hb h, ?_⟩
  have e : decodePoly (minus a b) = decodePoly a - decodePoly b := by
    unfold decodePoly
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [val_minus ha.tight hb.tight (mem_range.mp hi), Int.cast_sub, sub_smul]
  change Bound _ (↑(s.e+t.e : ℕ) : ℝ)
  rw [Nat.cast_add, e, smul_sub, sub_sub_sub_comm]
  exact ea.sub eb

theorem Models.neg (hu : Models s u) : Models (-s) (-u) := by
  intro h
  obtain ⟨a, ha, ea⟩ := hu h
  refine ⟨opposite a, ha.neg, ?_⟩
  have e : decodePoly (opposite a) = -decodePoly a := by
    unfold decodePoly
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [val_opposite ha.tight (mem_range.mp hi), Int.cast_neg, neg_smul]
  rw [e, smul_neg, neg_sub_neg, ← neg_sub]
  change Bound _ (s.e : ℝ)
  refine ⟨ea.1, fun L K hk hl => ?_⟩
  rw [map_neg, abs_neg]
  exact ea.2 L K hk hl

end
end Enclosure
