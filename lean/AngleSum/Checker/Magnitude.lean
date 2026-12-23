import AngleSum.Checker.Packed

namespace DyadicPack

def mass : Nat → Word → Nat
  | 0, _ => 0
  | n+1, a => a 0 + mass n (fun i => a (i+1))

theorem mass_le {n b : Nat} {a : Word} (h : ∀ i, i < n → a i ≤ b) :
    mass n a ≤ n * b := by
  induction n generalizing a with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h (i+1) (by omega)) (h 0 (by omega))

theorem pack_mod (w n : Nat) (a : Word) :
    pack w n a % (2^w-1) = mass n a % (2^w-1) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pack, mass]
    let y := pack w n (fun i => a (i+1))
    have e : a 0 + 2^w*y = (a 0+y) + (2^w-1)*y := by
      rw [Nat.sub_mul, Nat.one_mul]
      have := Nat.mul_le_mul_right y (Nat.two_pow_pos w)
      omega
    rw [e, Nat.add_mul_mod_self_left, ← Nat.add_mod_mod, ih, Nat.add_mod_mod]

theorem pack_drop {a : Word} {w n : Nat} (k : Nat) (h : Fits w (k+n) a) :
    pack w (k+n) a >>> (k*w) = pack w n (fun i => a (k+i)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.pow_mul]
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add] at h ⊢
    rw [Nat.pow_succ, Nat.mul_comm _ (2^w), ← Nat.div_div_eq_div_mul,
      (unpack h).1, ih h.tail]
    exact pack_congr fun i _ => by simp [Nat.succ_add]

end DyadicPack

namespace Trial
open DyadicPack

theorem Tight.mag_le {a : Word} (ha : Tight a) (i : Nat) (hi : i < 105) :
    magAt a i ≤ 2^76 := by
  unfold magAt repeatAt
  split
  · rename_i he
    have := ha.2 i hi he
    omega
  · rename_i he
    rw [ha.1 i hi (by simpa using he)]
    decide

theorem total_mags {a : Word} (ha : Tight a) :
    total (mags (pack W 105 a)) = mass 105 (magAt a) := by
  rw [mags_eq ha]
  change pack W 105 (magAt a) % (2^W-1) = _
  rw [pack_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (mass_le ha.mag_le) (by decide))]

theorem coeff_eq {a : Word} (ha : Tight a) {i : Nat} (hi : i < 105) :
    coeff (pack W 105 a) i = (a i : Int) - B := by
  unfold coeff
  change (↑((pack W 105 a >>> (W*i)) &&& (2^W - 1)) : Int) - B = _
  rw [Nat.and_two_pow_sub_one_eq_mod, pack_digit ha.fits i hi]

theorem center_eq {e : Nat} {ok : Bool} {a : Word} (ha : Tight a) :
    center ⟨pack W 105 a, e, ok⟩ = (a 0 : Int) - B := by
  unfold center
  change (↑(pack W 105 a &&& (2^W-1)) : Int) - B = _
  rw [Nat.and_two_pow_sub_one_eq_mod, (unpack ha.fits).2]

theorem radius_eq {e : Nat} {ok : Bool} {a : Word} (ha : Tight a) :
    radius ⟨pack W 105 a, e, ok⟩ = mass 104 (fun i => magAt a (i+1)) + e := by
  unfold radius
  rw [center_eq ha]
  change total (mags (pack W 105 a)) - magAt a 0 + e = _
  rw [total_mags ha, mass, Nat.add_sub_cancel_left]

end Trial
