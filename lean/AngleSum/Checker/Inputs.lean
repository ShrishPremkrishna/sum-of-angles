import AngleSum.Checker.Models
set_option maxHeartbeats 160000
set_option Elab.async false

namespace Enclosure
open Trial DyadicPack Finset
noncomputable section

def const (r : ℝ) : Fn := fun _ => r

theorem const_bound (r : ℝ) : Bound (const r) |r| := by
  have e : const r = r • mon 0 0 0 := by ext; simp [const, mon]
  rw [e]
  exact (monomial 0 0 0).atom r

def replace (a : Word) (m i : ℕ) := if i = 0 then m else a i

theorem pack_replace (a : Word) (m : ℕ) :
    pack W 105 (replace a m) = pack W 105 a - a 0 + m := by
  have e : (fun i => replace a m (i+1)) = fun i => a (i+1) := by
    ext; simp [replace]
  have step (n : ℕ) (f : Word) : pack W (n+1) f =
      f 0 + 2^W * pack W n (fun i => f (i+1)) := rfl
  rw [step 104 (replace a m), step 104 a, e, Nat.add_sub_cancel_left, Nat.add_comm _ m]
  rfl

theorem replace_tight {a : Word} (ha : Tight a) :
    Tight (replace a B) := by
  constructor
  · intro i hi h
    cases i with
    | zero => exact False.elim ((by decide : active 0 ≠ false) h)
    | succ i =>
      rw [replace, ite_eq_right (Nat.succ_ne_zero _)]
      exact ha.1 (i+1) hi h
  · intro i hi h
    cases i with
    | zero =>
      rw [replace, ite_eq_left rfl]
      exact ⟨Nat.sub_le B (2^76), Nat.le_add_right B (2^76)⟩
    | succ i =>
      rw [replace, ite_eq_right (Nat.succ_ne_zero _)]
      exact ha.2 (i+1) hi h

theorem decode_replace (a : Word) (m : ℕ) :
    decodePoly (replace a m) =
    decodePoly a + const ((m : ℝ) - ↑(a 0)) := by
  have h : const ((m : ℝ) - ↑(a 0)) =
      ∑ i ∈ lanes, if i = 0 then const ((m : ℝ) - ↑(a 0)) else (0 : Fn) := by
    simp [lanes]
  unfold decodePoly
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i
    ext p
    have hm : monoAt 0 p = 1 := by simp [monoAt, mon, xDeg, yDeg, zDeg]
    simp only [Trial.val, replace, ite_true, Int.cast_sub, Int.cast_natCast, Pi.smul_apply,
      smul_eq_mul, hm, Pi.add_apply, const]
    ring
  · simp [Trial.val, replace, hi]

theorem decode_bias : decodePoly (repeatAt B) = 0 := by
  simp [decodePoly, Trial.val]

theorem scalar_encodes {v : ℤ} {e : ℕ} (h : (scalar v e).ok = true) :
    Encodes (scalar v e) (replace (repeatAt B) ((B : ℤ)+v).toNat) := by
  have hv : v.natAbs < B := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have e0 : repeatAt B 0 = B := rfl
  have hb : B ≤ bias := by decide +kernel
  refine encodes_mk h ?_ ?_ ?_
  · rw [pack_replace, ← bias_eq, e0]
    omega
  · intro i _ hi
    cases i with
    | zero => exact False.elim ((by decide : active 0 ≠ false) hi)
    | succ i => simp [replace, repeatAt, hi]
  · intro i _
    cases i with
    | zero => change ((B : ℤ)+v).toNat < 2*B; omega
    | succ i =>
      have hb' : 0 < B := by decide
      simp only [replace, Nat.succ_ne_zero, ite_false, repeatAt]
      split <;> omega

theorem scalar_model {v : ℤ} {r : ℝ} {e : ℕ} (hr : |(F : ℝ)*r - ↑v| ≤ ↑e) :
    Models (scalar v e) (const r) := by
  intro h
  refine ⟨_, scalar_encodes h, ?_⟩
  have hv : v.natAbs < B := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have he : (↑(((B : ℤ)+v).toNat) : ℝ) - ↑(repeatAt B 0) = ↑v := by
    rw [show repeatAt B 0 = B from rfl, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      Int.cast_add, Int.cast_natCast]
    ring
  rw [decode_replace, decode_bias, zero_add, he]
  change Bound ((F : ℝ) • const r - const ↑v) (e : ℝ)
  have hconst : (F : ℝ) • const r - const ↑v = const ((F : ℝ)*r - ↑v) := rfl
  rw [hconst]
  exact (const_bound _).mono hr

def recenter (s : T) : T :=
  ⟨(s.p - Nat.land s.p (R-1)) + B, s.e, s.ok⟩

theorem recenter_encodes {a : Word} {s : T} (h : Encodes s a) :
    Encodes (recenter s) (replace a B) := by
  refine ⟨?_, replace_tight h.tight⟩
  change s.p - (s.p &&& (2^W - 1)) + B = _
  rw [h.word, Nat.and_two_pow_sub_one_eq_mod, (unpack h.tight.fits).2, pack_replace]

theorem center_val {a : Word} {s : T} (ha : Encodes s a) :
    center s = Trial.val a 0 := by
  unfold center
  change (↑(s.p &&& (2^W - 1)) : ℤ) - B = _
  rw [ha.word, Nat.and_two_pow_sub_one_eq_mod, (unpack ha.tight.fits).2]
  rfl

theorem Models.recenter {s : T} {u : Fn} (hu : Models s u) :
    Models (Enclosure.recenter s) (u - const ((center s : ℝ) / F)) := by
  intro h
  obtain ⟨a, ha, he⟩ := hu h
  refine ⟨_, recenter_encodes ha, ?_⟩
  rw [decode_replace, center_val ha]
  have eq : (F : ℝ) • (u - const ((Trial.val a 0 : ℝ) / F)) -
      (decodePoly a + const ((B : ℝ) - ↑(a 0))) = (F : ℝ) • u - decodePoly a := by
    ext p
    simp only [Trial.val, show repeatAt B 0 = B from rfl, Int.cast_sub, Int.cast_natCast,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, const, smul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ Fpos.ne']
    ring
  rw [eq]
  exact he

end
end Enclosure
