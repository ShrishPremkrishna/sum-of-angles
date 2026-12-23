/-! Low digit first, with a variable bit width. All sums in this file
are identities of natural numbers, even before a bound on digits. -/
namespace DyadicPack

abbrev Word := Nat → Nat
def pack (w : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | n+1, d => d 0 + 2^w * pack w n (fun i => d (i+1))

variable {w n : Nat} {a b : Word}

def Fits (w n : Nat) (a : Word) : Prop := ∀ i, i < n → a i < 2^w

theorem Fits.tail (h : Fits w (n+1) a) : Fits w n (fun i => a (i+1)) :=
  fun _i hi => h _ (Nat.succ_lt_succ hi)

theorem pack_congr (h : ∀ i, i < n → a i = b i) : pack w n a = pack w n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega)]
    exact congrArg (fun k => b 0 + 2^w * k) (ih fun i hi => h (i+1) (by omega))

theorem pack_add (w n : Nat) (a b : Word) :
    pack w n (fun i => a i + b i) = pack w n a + pack w n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, pack, ih (fun i => a (i+1)) (fun i => b (i+1)), Nat.mul_add]
    omega

theorem pack_mul (w n : Nat) (a : Word) (k : Nat) :
    pack w n (fun i => a i * k) = pack w n a * k := by
  induction n generalizing a with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, ih (fun i => a (i+1)), Nat.add_mul, Nat.mul_assoc]

theorem pack_sub (h : ∀ i, i < n → b i ≤ a i) :
    pack w n a - pack w n b = pack w n (fun i => a i - b i) := by
  apply Nat.sub_eq_of_eq_add
  rw [← pack_add]
  exact pack_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

theorem unpack (h : Fits w (n+1) a) :
    pack w (n+1) a / 2^w = pack w n (fun i => a (i+1)) ∧
    pack w (n+1) a % 2^w = a 0 :=
  (Nat.div_mod_unique (Nat.two_pow_pos w)).mpr ⟨by rw [pack], h 0 (by omega)⟩

theorem pack_inj (ha : Fits w n a) (hb : Fits w n b) (e : pack w n a = pack w n b) :
    ∀ i, i < n → a i = b i := by
  induction n generalizing a b with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rw [← (unpack ha).2, e, (unpack hb).2]
    | succ i =>
      exact ih ha.tail hb.tail (by rw [← (unpack ha).1, e, (unpack hb).1]) i (by omega)

theorem pack_and (ha : Fits w n a) (hb : Fits w n b) :
    pack w n a &&& pack w n b = pack w n (fun i => a i &&& b i) := by
  induction n generalizing a b with
  | zero => simp [pack]
  | succ n ih =>
    rw [← Nat.mod_add_div (pack w (n+1) a &&& pack w (n+1) b) (2^w),
      Nat.and_mod_two_pow, Nat.and_div_two_pow, (unpack ha).2, (unpack hb).2,
      (unpack ha).1, (unpack hb).1, ih ha.tail hb.tail]
    rfl

theorem highMask {x k w : Nat} (hw : k ≤ w) (hx : x < 2^w) :
    x &&& (2^w - 2^k) = 2^k * (x / 2^k) := by
  let m := 2^(w-k)
  have he : 2^w = m * 2^k := by
    unfold m
    rw [← Nat.pow_add, Nat.sub_add_cancel hw]
  have hm : 2^w - 2^k = (m-1) * 2^k := by
    rw [he, Nat.sub_mul, Nat.one_mul]
  have hl : x / 2^k < m := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (he ▸ hx)
  rw [hm, ← Nat.mod_add_div (x &&& (m-1) * 2^k) (2^k), Nat.and_mod_two_pow,
    Nat.mul_mod_left, Nat.and_zero, Nat.zero_add, Nat.and_div_two_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.and_two_pow_sub_one_of_lt_two_pow hl]

theorem pack_shift_and {k : Nat} (ha : Fits w n a)
    (hb : Fits w n (fun i => b i * 2^k)) :
    (pack w n a >>> k) &&& pack w n b =
      pack w n (fun i => (a i >>> k) &&& b i) := by
  have h (x y : Nat) : x &&& (y * 2^k) = ((x >>> k) &&& y) * 2^k := by
    rw [← Nat.mod_add_div (x &&& (y * 2^k)) (2^k), Nat.and_mod_two_pow,
      Nat.mul_mod_left, Nat.and_zero, Nat.zero_add, Nat.and_div_two_pow,
      Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.shiftRight_eq_div_pow,
      Nat.mul_comm (2^k)]
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
  rw [← h, ← pack_mul, pack_and ha hb, ← pack_mul]
  exact pack_congr fun i _ => h (a i) (b i)

theorem pack_digit (ha : Fits w n a) (i : Nat) (hi : i < n) :
    (pack w n a >>> (w*i)) % 2^w = a i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  induction i generalizing n a with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [Nat.pow_zero, Nat.div_one, (unpack ha).2]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_succ, Nat.mul_comm _ (2^w), ← Nat.div_div_eq_div_mul, (unpack ha).1]
      exact ih ha.tail (by omega)

end DyadicPack
