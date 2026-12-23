import AngleSum.Checker.ChartInterpret

/-! Every point of a root box belongs to an accepted leaf. The depth
bound gives an independent dyadic invariant for exact recentering. -/
noncomputable section
namespace FejesToth.Charts
open Trial

def InSeg (s : Seg) (x : ℝ) := (s.lo:ℝ) ≤ x*F ∧ x*F ≤ s.hi
def InBox (b : Box) (x y z : ℝ) := InSeg b.x x ∧ InSeg b.y y ∧ InSeg b.z z

theorem in_start {i : ℕ} {x y z : ℝ} (hi : i < 7) (hd : domain i x y z) :
    InBox (start i) x y z := by
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,he,he'⟩ := hd
  interval_cases i <;> norm_num [InBox, InSeg, start, unitSeg, F,
    Nat.shiftLeft_eq] at he he' ⊢ <;> repeat' first | apply And.intro | linarith

theorem in_cut {j : ℕ} {b : Box} {x y z : ℝ} (h : InBox b x y z) :
    InBox (cut b j false) x y z ∨ InBox (cut b j true) x y z := by
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩ := h
  unfold cut
  split_ifs <;> simp only [InBox,InSeg,bisect,Bool.false_eq_true,↓reduceIte,
    hx,hx',hy,hy',hz,hz',true_and,and_true] <;> exact le_total _ _

theorem bit_mask (p d : ℕ) : (Nat.land p (1 <<< d) != 0) = p.testBit d := by
  rw [Nat.shiftLeft_eq,one_mul]
  change (p &&& 2^d != 0) = _
  have e : p &&& 2^d = if p.testBit d then 2^d else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : d = j
    · subst j; cases p.testBit d <;> simp
    · split <;> simp [h]
  rw [e]
  cases p.testBit d <;> simp

theorem decode_mod (i p d : ℕ) : decode i (p % 2^d) d = decode i p d := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [decode,decode,bit_mask,bit_mask,Nat.testBit_mod_two_pow,
      ← ih (p % 2^(d+1)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ d)), ih]
    simp

theorem children (i : ℕ) {d p : ℕ} (hp : p < 2^d) :
    decode i p (d+1) = cut (decode i p d) d false ∧
    decode i (p+(1 <<< d)) (d+1) = cut (decode i p d) d true := by
  rw [decode,decode,bit_mask,bit_mask,Nat.testBit_lt_two_pow hp,Nat.shiftLeft_eq,one_mul,
    ← decode_mod i (p+2^d) d, Nat.add_mod_right, Nat.mod_eq_of_lt hp,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rw [Nat.two_pow_succ]; omega)]
  exact ⟨rfl,rfl⟩

theorem covered_leaf {i : ℕ} {pos : Bool} {d p : ℕ} (t : Cover i pos d p)
    (hp : p < 2^d) {x y z : ℝ} (h : InBox (decode i p d) x y z) :
    ∃ n m, accept i pos n m = true ∧ InBox (decode i m n) x y z := by
  induction t with
  | leaf e => exact ⟨_,_,e,h⟩
  | @split d p _ _ left right =>
    rcases in_cut (j := d) h with e|e
    · exact left (by rw [Nat.two_pow_succ]; omega) (by rwa [(children i hp).1])
    · exact right (by rw [Nat.two_pow_succ,Nat.shiftLeft_eq,one_mul]; omega)
        (by rwa [(children i hp).2])

structure OnGrid (d : ℕ) (s : Seg) : Prop where
  le : s.lo ≤ s.hi
  hi : s.hi ≤ F
  lo_dvd : 2^(62-d) ∣ s.lo
  hi_dvd : 2^(62-d) ∣ s.hi

def Grid (d : ℕ) (b : Box) := OnGrid d b.x ∧ OnGrid d b.y ∧ OnGrid d b.z

theorem OnGrid.next {s : Seg} {d : ℕ} (e : OnGrid d s) : OnGrid (d+1) s := by
  have hp := Nat.pow_dvd_pow 2 (show 62-(d+1) ≤ 62-d by omega)
  exact ⟨e.le,e.hi,hp.trans e.lo_dvd,hp.trans e.hi_dvd⟩

theorem OnGrid.bisect {s : Seg} {d : ℕ} (e : OnGrid d s) (hd : d < 62) (b : Bool) :
    OnGrid (d+1) (Trial.bisect s b) := by
  have hm : 2^(62-(d+1)) ∣ (s.lo+s.hi)/2 := by
    have h := dvd_add e.lo_dvd e.hi_dvd
    rw [show 62-d = 62-(d+1)+1 by omega,pow_succ] at h
    obtain ⟨k,hk⟩ := h
    rw [hk,mul_right_comm,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have hle := e.le
  have hhi := e.hi
  cases b
  · exact ⟨show s.lo ≤ (s.lo+s.hi)/2 by omega,show (s.lo+s.hi)/2 ≤ F by omega,
      e.next.lo_dvd,hm⟩
  · exact ⟨show (s.lo+s.hi)/2 ≤ s.hi by omega,e.hi,hm,e.next.hi_dvd⟩

theorem grid {i p d : ℕ} (hi : i < 7) (hd : d ≤ 45) : Grid d (decode i p d) := by
  induction d with
  | zero =>
    interval_cases i <;> norm_num [Grid,decode,start,unitSeg] <;>
      repeat' first | apply And.intro | apply OnGrid.mk | decide
  | succ d ih =>
    obtain ⟨hx,hy,hz⟩ := ih (by omega)
    rw [decode,cut]
    split_ifs
    · exact ⟨hx.bisect (by omega) _,hy.next,hz.next⟩
    · exact ⟨hx.next,hy.bisect (by omega) _,hz.next⟩
    · exact ⟨hx.next,hy.next,hz.bisect (by omega) _⟩

theorem OnGrid.even {s : Seg} {d : ℕ} (e : OnGrid d s) (hd : d ≤ 45) :
    2 ∣ s.lo ∧ 2 ∣ s.hi := by
  have h : 2 ∣ 2^(62-d) := dvd_pow_self _ (by omega)
  exact ⟨h.trans e.lo_dvd,h.trans e.hi_dvd⟩

end FejesToth.Charts
