import AngleSum.Checker.Digits
import AngleSum.Checker.CertificateTrial

/-! Specialization to the packed Taylor arithmetic in CertificateTrial. -/
namespace Trial
open DyadicPack

def active (i : Nat) : Bool :=
  [0,26,52,78,104,22,48,74,100,44,70,96,66,92,88,21,47,73,99,43,69,95,
   65,91,87,42,68,94,64,90,86,63,89,85,84].contains i

def repeatAt (d : Nat) (i : Nat) := if active i then d else 0

theorem slots_eq : slots = pack W 105 (repeatAt 1) := by decide +kernel

theorem lamps (d : Nat) : slots * d = pack W 105 (repeatAt d) := by
  rw [slots_eq, ← pack_mul]
  exact pack_congr fun i _ => by simp [repeatAt]; split <;> simp

theorem bias_eq : bias = pack W 105 (repeatAt B) := lamps B

theorem fits_repeat {d : Nat} (hd : d < R) : Fits W 105 (repeatAt d) := by
  intro i _
  change repeatAt d i < R
  unfold repeatAt
  split <;> omega

def Supported (a : Word) : Prop := ∀ i, i < 105 → active i = false → a i = 0

def Tight (a : Word) : Prop :=
  Supported a ∧ ∀ i, i < 105 → active i = true →
    B - 2^76 ≤ a i ∧ a i ≤ B + 2^76

theorem Tight.small {a : Word} (ha : Tight a) (i : Nat) (hi : i < 105) :
    a i < 2 * B := by
  cases h : active i with
  | false => rw [ha.1 _ hi h]; decide
  | true =>
    have := ha.2 _ hi h
    have : 2^76 < B := by decide
    omega

theorem Tight.fits {a : Word} (ha : Tight a) : Fits W 105 a :=
  fun i hi => Nat.lt_trans (ha.small i hi) (by decide)

theorem mk_tight {a : Word} (hs : Supported a)
    (hr : ∀ i, i < 105 → a i < 2 * B) {e : Nat} {ok : Bool}
    (h : (mk (pack W 105 a) e ok).ok = true) : Tight a := by
  have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  change (pack W 105 a + slots * 2^76) &&& (slots * (R - 2^77)) = bias at he
  rw [lamps, lamps, ← pack_add, bias_eq] at he
  have hp : Fits W 105 (fun i => a i + repeatAt (2^76) i) := by
    intro i hi
    have := hr i hi
    have : 2*B + 2^76 < 2^W := by decide
    simp only [repeatAt]
    split <;> omega
  have hm : Fits W 105 (repeatAt (R-2^77)) := fits_repeat (by decide)
  rw [pack_and hp hm] at he
  refine ⟨hs, fun i hi hact => ?_⟩
  have eqi := pack_inj (fun j hj => Nat.and_lt_two_pow _ (hm j hj))
    (fits_repeat (d := B) (by decide)) he i hi
  have hh := hp i hi
  simp only [repeatAt, hact, ite_true] at eqi hh
  change (a i + 2^76) &&& (2^W - 2^77) = B at eqi
  rw [highMask (by decide) hh] at eqi
  have heq := Nat.mod_add_div (a i + 2^76) (2^77)
  have hlt := Nat.mod_lt (a i + 2^76) (Nat.two_pow_pos 77)
  omega

theorem detectBit {x : Nat} (h : x < 2 * B) :
    x &&& B = if x < B then 0 else B := by
  have hh : x < 2^97 := h
  have e : x &&& B = 2^96 * (x / 2^96) := highMask (by decide : 96 ≤ 97) hh
  rw [e]
  change 2^96 * (x / 2^96) = if x < 2^96 then 0 else 2^96
  split <;> omega

def strip (x : Nat) := x - x / B

theorem pack_strip {a : Word} (ha : ∀ i, i < 105 → a i = 0 ∨ a i = B) :
    pack W 105 a - (pack W 105 a >>> 96) = pack W 105 (fun i => strip (a i)) := by
  have e : pack W 105 (fun i => a i / B) * B = pack W 105 a := by
    rw [← pack_mul]
    refine pack_congr fun i hi => ?_
    rcases ha i hi with h|h <;> rw [h] <;> decide
  have ed := congrArg (fun j => j / B) e
  rw [Nat.mul_div_cancel _ (by decide : 0 < B)] at ed
  rw [Nat.shiftRight_eq_div_pow]
  change pack W 105 a - pack W 105 a / B = _
  rw [← ed, pack_sub (fun _ _ => Nat.div_le_self _ _)]
  rfl

def magAt (a : Word) (i : Nat) := ((a i : Int) - repeatAt B i).natAbs

theorem mag_lane {x b : Nat} (h : x < 2 * B)
    (hb : (b = B ∧ 0 < x) ∨ (b = 0 ∧ x = 0)) :
    let t := x &&& b
    ((x-t) &&& strip t) + ((b*2-x) &&& strip (b-t)) = ((x : Int) - b).natAbs := by
  dsimp only
  rcases hb with ⟨rfl,hx⟩|⟨rfl,rfl⟩
  · rw [detectBit h]
    have hs : strip B = 2^96 - 1 := by decide
    have hz : strip 0 = 0 := by decide
    split
    · rw [hz, Nat.and_zero, Nat.zero_add, Nat.sub_zero, hs, Nat.and_two_pow_sub_one_eq_mod]
      simp only [B, Nat.shiftLeft_eq, Nat.one_mul] at *
      omega
    · rw [hs, Nat.and_two_pow_sub_one_eq_mod, Nat.sub_self, hz, Nat.and_zero, Nat.add_zero]
      simp only [B, Nat.shiftLeft_eq, Nat.one_mul] at *
      omega
  · decide

theorem mags_eq {a : Word} (ha : Tight a) :
    mags (pack W 105 a) = pack W 105 (magAt a) := by
  let b := repeatAt B
  let t := fun i => a i &&& b i
  have hb : Fits W 105 b := fits_repeat (by decide)
  have tt : ∀ i, i < 105 → t i = 0 ∨ t i = B := by
    intro i hi
    dsimp only [t, b, repeatAt]
    split
    · rw [detectBit (ha.small i hi)]
      split <;> simp
    · simp
  have tc : ∀ i, i < 105 → b i - t i = 0 ∨ b i - t i = B := by
    intro i hi
    have := tt i hi
    unfold b repeatAt
    split <;> omega
  have ft {x : Word} (hx : ∀ i, i < 105 → x i = 0 ∨ x i = B) :
      Fits W 105 (fun i => strip (x i)) := by
    intro i hi
    change strip (x i) < 2^W
    rcases hx i hi with h|h <;> rw [h] <;> decide
  have h1 : ∀ i, i < 105 → t i ≤ b i := fun _ _ => Nat.and_le_right
  have h2 : ∀ i, i < 105 → t i ≤ a i := fun _ _ => Nat.and_le_left
  have h3 : ∀ i, i < 105 → a i ≤ b i * 2 := by
    intro i hi
    dsimp only [b, repeatAt]
    split
    · have := ha.small i hi; omega
    · rename_i h; rw [ha.1 i hi (by simpa using h)]; omega
  have h4 : Fits W 105 (fun i => a i - t i) :=
    fun i hi => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ha.fits i hi)
  have h5 : Fits W 105 (fun i => b i * 2 - a i) := by
    intro i _
    have : B * 2 < 2^W := by decide
    dsimp only [b, repeatAt]
    split <;> omega
  unfold mags
  change ((pack W 105 a - (pack W 105 a &&& bias)) &&&
      ((pack W 105 a &&& bias) - ((pack W 105 a &&& bias) >>> 96))) +
      ((2*bias - pack W 105 a) &&& ((bias - (pack W 105 a &&& bias)) -
        ((bias - (pack W 105 a &&& bias)) >>> 96))) = _
  rw [bias_eq, pack_and ha.fits hb, pack_sub h1, pack_sub h2, Nat.mul_comm 2,
    ← pack_mul, pack_sub h3, pack_strip tt, pack_strip tc, pack_and h4 (ft tt),
    pack_and h5 (ft tc), ← pack_add]
  refine pack_congr fun i hi => mag_lane (ha.small i hi) ?_
  dsimp only [b, repeatAt]
  cases h : active i with
  | true =>
    have := ha.2 i hi h
    have : 2^76 < B := by decide
    exact Or.inl ⟨rfl, by omega⟩
  | false => exact Or.inr ⟨rfl, ha.1 i hi h⟩

end Trial
