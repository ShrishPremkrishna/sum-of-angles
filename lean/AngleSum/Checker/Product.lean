import AngleSum.Checker.Convolution

namespace Trial
open DyadicPack

theorem evalZ_congr {a b : ZWord} {n : Nat} (h : ∀ i, i < n → a i = b i) :
    evalZ n a = evalZ n b := by
  apply sumZ_congr
  intro i hi
  rw [h i hi]

theorem offset_pack {c : ZWord} (h : Safe c) :
    (pack W 209 (offset c) : Int) = (guardDigits : Int) + evalZ 209 c := by
  rw [guard_eq, ← evalZ_pack, ← evalZ_pack, ← evalZ_add]
  exact evalZ_congr fun i hi => (h.bounds hi).1

theorem product_word {a b : Word} (ha : Tight a) (hb : Tight b) :
    pack W 105 a * pack W 105 b + bias*bias + guardDigits -
      bias*(pack W 105 a + pack W 105 b) =
    pack W 209 (offset (conv (val a) (val b))) := by
  have h := offset_pack (safe_conv (a := val a) (b := val b) ha.mag_le hb.mag_le)
  rw [evalZ_conv, evalZ_val, evalZ_val] at h
  apply Nat.sub_eq_of_eq_add
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [h]
  grind

def magZ (a : Word) (i : Nat) : Int := ↑(magAt a i)

def absConv (a b : Word) (i : Nat) := (conv (magZ a) (magZ b) i).toNat

theorem sumZ_nonneg {n : Nat} {a : ZWord} (h : ∀ i, i < n → 0 ≤ a i) :
    0 ≤ sumZ n a := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [sumZ]
    exact Int.add_nonneg (ih fun i hi => h i (by omega)) (h n (by omega))

theorem absConv_cast (a b : Word) (i : Nat) :
    (absConv a b i : Int) = conv (magZ a) (magZ b) i := by
  apply Int.toNat_of_nonneg
  apply sumZ_nonneg
  intro j _
  apply sumZ_nonneg
  intro k _
  split
  · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · exact Int.le_refl _

theorem absConv_bound {a b : Word} (ha : Tight a) (hb : Tight b)
    (i : Nat) (hi : i < 209) : absConv a b i ≤ 105 * 2^152 := by
  have h := safe_conv (a := magZ a) (b := magZ b) ha.mag_le hb.mag_le i hi
  have e (x : Int) : x.toNat ≤ x.natAbs := by omega
  unfold absConv
  exact Nat.le_trans (e (conv (magZ a) (magZ b) i)) h
theorem mags_product (a b : Word) :
    pack W 105 (magAt a) * pack W 105 (magAt b) = pack W 209 (absConv a b) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, ← evalZ_pack, ← evalZ_pack, ← evalZ_pack]
  change evalZ 105 (magZ a) * evalZ 105 (magZ b) = _
  rw [← evalZ_conv]
  exact evalZ_congr fun i _ => (absConv_cast a b i).symm

def tailMass (a b : Word) := mass 104 (fun i => absConv a b (105+i))

theorem loss_eq {a b : Word} (ha : Tight a) (hb : Tight b) :
    total ((mags (pack W 105 a) * mags (pack W 105 b)) >>> (105*W)) =
      tailMass a b := by
  have hf : Fits W (105+104) (absConv a b) :=
    fun i hi => Nat.lt_of_le_of_lt (absConv_bound ha hb i hi) (by decide)
  have hm : tailMass a b ≤ 104*(105*2^152) :=
    mass_le fun i hi => absConv_bound ha hb (105+i) (by omega)
  rw [mags_eq ha, mags_eq hb, mags_product, pack_drop 105 hf]
  change pack W 104 (fun i => absConv a b (105+i)) % (2^W-1) = _
  rw [pack_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm (by decide : 104*(105*2^152) < 2^W-1))

def times (a b : Word) := rounded (conv (val a) (val b))

theorem Encodes.mul {s t : T} {a b : Word} (hs : Encodes s a) (ht : Encodes t b)
    (h : (s*t).ok = true) : Encodes (s*t) (times a b) := by
  have hc := safe_conv (a := val a) (b := val b) hs.tight.mag_le ht.tight.mag_le
  refine encodes_mk h ?_ (rounded_supported _) hc.small
  rw [hs.word, ht.word, product_word hs.tight ht.tight]
  exact extract_rounded hc

theorem mul_error {s t : T} {a b : Word} (hs : Encodes s a) (ht : Encodes t b) :
    (s*t).e =
      (tailMass a b + (mass 105 (magAt a) + s.e)*t.e + mass 105 (magAt b)*s.e)/F + 19 := by
  change ((total ((mags s.p * mags t.p) >>> (105*W)) +
    (total (mags s.p) + s.e)*t.e + total (mags t.p)*s.e) >>> 64) + 19 = _
  rw [hs.word, ht.word, loss_eq hs.tight ht.tight, total_mags hs.tight,
    total_mags ht.tight, Nat.shiftRight_eq_div_pow]
  rfl

theorem mul_round {a b : Word} (ha : Tight a) (hb : Tight b)
    {i : Nat} (hi : i < 105) (act : active i = true) :
    ((F : Int) * val (times a b) i - conv (val a) (val b) i).natAbs ≤ F/2 :=
  (safe_conv (a := val a) (b := val b) ha.mag_le hb.mag_le).round_error hi act

end Trial
