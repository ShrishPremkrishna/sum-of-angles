import AngleSum.Checker.Rounding

/-! Invariant for arithmetic on successful packed Taylor models. -/
namespace Trial
open DyadicPack

structure Encodes (t : T) (a : Word) : Prop where
  word : t.p = pack W 105 a
  tight : Tight a

theorem Encodes.unique {t : T} {a b : Word} (ha : Encodes t a) (hb : Encodes t b)
    (i : Nat) (hi : i < 105) : a i = b i :=
  pack_inj ha.tight.fits hb.tight.fits (ha.word.symm.trans hb.word) i hi

theorem encodes_mk {a : Word} {p e : Nat} {ok : Bool} (h : (mk p e ok).ok = true)
    (he : p = pack W 105 a) (hs : Supported a) (hr : ∀ i, i < 105 → a i < 2*B) :
    Encodes (mk p e ok) a := by
  subst p
  exact ⟨rfl, mk_tight hs hr h⟩

variable {s t : T} {a b : Word}

def plus (a b : Word) (i : Nat) := a i + b i - repeatAt B i
def minus (a b : Word) (i : Nat) := a i + repeatAt B i - b i
def opposite (a : Word) (i : Nat) := repeatAt B i * 2 - a i

theorem Tight.interval (ha : Tight a) {i : Nat} (hi : i < 105) :
    (a i = 0 ∧ repeatAt B i = 0) ∨
    (repeatAt B i = B ∧ B - 2^76 ≤ a i ∧ a i ≤ B + 2^76) := by
  cases h : active i with
  | false => exact Or.inl ⟨ha.1 i hi h, by simp [repeatAt,h]⟩
  | true => exact Or.inr ⟨by simp [repeatAt,h], ha.2 i hi h⟩

theorem Encodes.add (hs : Encodes s a) (ht : Encodes t b)
    (h : (s+t).ok = true) : Encodes (s+t) (plus a b) := by
  have big : 2*2^76 < B := by decide
  refine encodes_mk h ?_ ?_ ?_
  · rw [hs.word, ht.word, bias_eq, ← pack_add, pack_sub]
    · rfl
    · intro i hi
      have := hs.tight.interval hi
      have := ht.tight.interval hi
      omega
  · intro i hi h'
    simp [plus, hs.tight.1 i hi h', ht.tight.1 i hi h', repeatAt, h']
  · intro i hi
    unfold plus
    have := hs.tight.interval hi
    have := ht.tight.interval hi
    omega

theorem Encodes.sub (hs : Encodes s a) (ht : Encodes t b)
    (h : (s-t).ok = true) : Encodes (s-t) (minus a b) := by
  have big : 2*2^76 < B := by decide
  refine encodes_mk h ?_ ?_ ?_
  · rw [hs.word, ht.word, bias_eq, ← pack_add, pack_sub]
    · rfl
    · intro i hi
      have := hs.tight.interval hi
      have := ht.tight.interval hi
      omega
  · intro i hi h'
    simp [minus, hs.tight.1 i hi h', ht.tight.1 i hi h', repeatAt, h']
  · intro i hi
    unfold minus
    have := hs.tight.interval hi
    have := ht.tight.interval hi
    omega

theorem Encodes.neg (hs : Encodes s a) : Encodes (-s) (opposite a) := by
  have big : 2*2^76 < B := by decide
  constructor
  · change 2*bias - s.p = _
    rw [hs.word, bias_eq, Nat.mul_comm 2, ← pack_mul, pack_sub]
    · rfl
    · intro i hi
      have := hs.tight.interval hi
      omega
  · constructor
    · intro i hi h'
      simp [opposite, repeatAt, h', hs.tight.1 i hi h']
    · intro i hi h'
      have := hs.tight.2 i hi h'
      simp only [opposite, repeatAt, h', ite_true]
      omega

theorem val_plus (ha : Tight a) (hb : Tight b) {i : Nat} (hi : i < 105) :
    val (plus a b) i = val a i + val b i := by
  have big : 2*2^76 < B := by decide
  have := ha.interval hi
  have := hb.interval hi
  unfold val plus
  omega

theorem val_minus (ha : Tight a) (hb : Tight b) {i : Nat} (hi : i < 105) :
    val (minus a b) i = val a i - val b i := by
  have big : 2*2^76 < B := by decide
  have := ha.interval hi
  have := hb.interval hi
  unfold val minus
  omega

theorem val_opposite (ha : Tight a) {i : Nat} (hi : i < 105) :
    val (opposite a) i = -val a i := by
  have big : 2*2^76 < B := by decide
  have := ha.interval hi
  unfold val opposite
  omega

end Trial
