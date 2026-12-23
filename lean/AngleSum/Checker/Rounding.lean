import AngleSum.Checker.Magnitude

/-! Recover rounded digits from the word storing a guarded convolution.
The input to this part can be any signed convolution with the stated bound. -/
namespace Trial
open DyadicPack

abbrev ZWord := Nat → Int

def val (a : Word) (i : Nat) : Int := (a i : Int) - repeatAt B i

def offsetVal : Nat := B*F + F/2

def offset (c : ZWord) (i : Nat) := ((offsetVal : Int) + c i).toNat

def Safe (c : ZWord) := ∀ i, i < 209 → (c i).natAbs ≤ 105 * 2^152

def rounded (c : ZWord) (i : Nat) := if active i then offset c i / F else 0

theorem guard_eq : guardDigits = pack W 209 (fun _ => offsetVal) := by
  decide +kernel

theorem Safe.bounds {c : ZWord} (h : Safe c) {i : Nat} (hi : i < 209) :
    (offset c i : Int) = (offsetVal : Int) + c i ∧ offset c i < 2 * B * F := by
  have hh := h i hi
  change _ ≤ 105 * 2^152 at hh
  have u : offsetVal = 2^160 + 2^63 := by decide
  have v : 2 * B * F = 2^161 := by decide
  unfold offset
  omega

theorem Safe.fits {c : ZWord} (h : Safe c) : Fits W 209 (offset c) :=
  fun _ hi => Nat.lt_trans (h.bounds hi).2 (by decide)

theorem rounded_supported (c : ZWord) : Supported (rounded c) := by
  intro i _ hi
  simp [rounded, hi]

theorem Safe.small {c : ZWord} (h : Safe c) (i : Nat) (hi : i < 105) :
    rounded c i < 2 * B := by
  unfold rounded
  split
  · exact (Nat.div_lt_iff_lt_mul (by decide : F > 0)).mpr (h.bounds (by omega)).2
  · decide

theorem Safe.round_error {c : ZWord} (h : Safe c) {i : Nat} (hi : i < 105)
    (act : active i = true) :
    ((F : Int) * val (rounded c) i - c i).natAbs ≤ F/2 := by
  have e := (h.bounds (i := i) (by omega)).1
  have eq := Nat.mod_add_div (offset c i) F
  have hl := Nat.mod_lt (offset c i) (by decide : F > 0)
  simp only [val, rounded, repeatAt, act, ite_true, offsetVal, B, F,
    Nat.shiftLeft_eq, Nat.one_mul] at *
  omega

theorem extract_rounded {c : ZWord} (h : Safe c) :
    (pack W 209 (offset c) >>> 64) &&& (slots*(2*B-1)) =
      pack W 105 (rounded c) := by
  let m := fun i => if i < 105 then repeatAt (2*B-1) i else 0
  have em : slots*(2*B-1) = pack W 209 m := by
    unfold m
    decide +kernel
  have hm : Fits W 209 (fun i => m i * 2^64) := by
    intro i _
    change m i * 2^64 < 2^W
    unfold m repeatAt
    split <;> try split
    all_goals decide
  rw [em, pack_shift_and h.fits hm]
  have same : ∀ i, i < 209 →
      ((offset c i >>> 64) &&& m i) = if i < 105 then rounded c i else 0 := by
    intro i hi
    unfold m repeatAt rounded
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hx : i < 105
    · simp only [hx, ite_true]
      split
      · have hb : offset c i / 2^64 < 2^97 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr (h.bounds hi).2
        exact Nat.and_two_pow_sub_one_of_lt_two_pow hb
      · exact Nat.and_zero _
    · simp [hx]
  rw [pack_congr same]
  suffices ∀ (n k : Nat) (d : Word), k ≤ n →
      pack W n (fun i => if i < k then d i else 0) = pack W k d by
    exact this 209 105 _ (by decide)
  intro n
  induction n with
  | zero =>
    intro k d hk
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    intro k d hk
    cases k with
    | zero =>
      have hz := ih 0 d (by omega)
      simp only [Nat.not_lt_zero, ite_false, pack] at hz ⊢
      rw [hz, Nat.mul_zero]
    | succ k =>
      rw [pack, pack, ← ih k (fun i => d (i+1)) (by omega)]
      simp

end Trial
