import AngleSum.Checker.Affine

/-! The product in the packed representation is an ordinary signed
convolution before its high terms are dropped. -/
namespace Trial
open DyadicPack

def sumZ : Nat → ZWord → Int
  | 0, _ => 0
  | n+1, d => sumZ n d + d n

theorem sumZ_congr {n : Nat} {a b : ZWord} (h : ∀ i, i < n → a i = b i) :
    sumZ n a = sumZ n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumZ, sumZ, ih (fun i hi => h _ (by omega)), h n (by omega)]

theorem sumZ_zero (n : Nat) : sumZ n (fun _ => 0) = 0 := by
  induction n <;> simp [sumZ, *]

theorem sumZ_cons (n : Nat) (a : ZWord) :
    sumZ (n+1) a = a 0 + sumZ n (fun i => a (i+1)) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ, ih, Int.add_assoc]; rfl

theorem sumZ_add (n : Nat) (a b : ZWord) :
    sumZ n (fun i => a i + b i) = sumZ n a + sumZ n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega

theorem sumZ_mul (n : Nat) (a : ZWord) (x : Int) :
    sumZ n a * x = sumZ n (fun i => a i * x) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ, Int.add_mul, ih, sumZ]

theorem mul_sumZ (n : Nat) (a : ZWord) (x : Int) :
    x * sumZ n a = sumZ n (fun i => x * a i) := by
  rw [Int.mul_comm, sumZ_mul]
  exact sumZ_congr fun i _ => Int.mul_comm _ _

theorem sumZ_swap (n m : Nat) (a : Nat → ZWord) :
    sumZ n (fun i => sumZ m (a i)) = sumZ m (fun j => sumZ n (fun i => a i j)) := by
  induction n with
  | zero => exact (sumZ_zero m).symm
  | succ n ih =>
    rw [sumZ, ih, ← sumZ_add]
    rfl

theorem sumZ_single (n k : Nat) (x : Int) :
    sumZ n (fun i => if i = k then x else 0) = if k < n then x else 0 := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ, ih]; split <;> split <;> split <;> omega

theorem sumZ_bound {n b : Nat} {a : ZWord} (h : ∀ i, i < n → (a i).natAbs ≤ b) :
    (sumZ n a).natAbs ≤ n * b := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [sumZ, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

def evalZ (n : Nat) (a : ZWord) := sumZ n (fun i => a i * (R : Int)^i)

theorem evalZ_pack (n : Nat) (a : Word) :
    evalZ n (fun i => ↑(a i)) = (pack W n a : Int) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold evalZ
    rw [sumZ_cons, Int.pow_zero, Int.mul_one, pack, Int.natCast_add, Int.natCast_mul,
      ← ih (fun i => a (i+1)), evalZ, mul_sumZ]
    apply congrArg (fun x => (a 0 : Int) + x)
    apply sumZ_congr
    intro i _
    change (a (i+1) : Int) * (R : Int)^(i+1) = (R : Int) * (↑(a (i+1)) * (R : Int)^i)
    rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm _ (R : Int)]

theorem evalZ_add (n : Nat) (a b : ZWord) :
    evalZ n (fun i => a i + b i) = evalZ n a + evalZ n b := by
  unfold evalZ
  simp only [Int.add_mul, sumZ_add]

theorem evalZ_val (a : Word) :
    evalZ 105 (val a) = (pack W 105 a : Int) - bias := by
  have e := evalZ_add 105 (val a) (fun i => ↑(repeatAt B i))
  simp only [val, Int.sub_add_cancel] at e
  rw [evalZ_pack, evalZ_pack, ← bias_eq] at e
  omega

def conv (a b : ZWord) (k : Nat) : Int :=
  sumZ 105 fun i => sumZ 105 fun j => if k = i+j then a i * b j else 0

theorem evalZ_conv (a b : ZWord) :
    evalZ 209 (conv a b) = evalZ 105 a * evalZ 105 b := by
  unfold evalZ conv
  simp only [sumZ_mul]
  rw [sumZ_swap 209 105]
  apply sumZ_congr
  intro i hi
  rw [sumZ_swap 209 105, mul_sumZ]
  apply sumZ_congr
  intro j hj
  have e : i+j < 209 := by omega
  calc
    _ = sumZ 209 (fun k => if k = i+j then a i * b j * (R : Int)^(i+j) else 0) := by
      apply sumZ_congr
      intro k _
      split <;> simp [*]
    _ = _ := by rw [sumZ_single, ite_eq_left e, Int.pow_add]; grind

theorem safe_conv {a b : ZWord} (ha : ∀ i, i < 105 → (a i).natAbs ≤ 2^76)
    (hb : ∀ i, i < 105 → (b i).natAbs ≤ 2^76) : Safe (conv a b) := by
  intro k _
  apply sumZ_bound
  intro i hi
  by_cases h : i ≤ k
  · have e : (fun j => if k = i+j then a i*b j else 0) =
        (fun j => if j = k-i then a i*b (k-i) else 0) := by
      funext j
      by_cases he : k = i+j
      · have hj : j = k-i := by omega
        rw [ite_eq_left he, ite_eq_left hj, hj]
      · rw [ite_eq_right he, ite_eq_right (by omega : j ≠ k-i)]
    rw [e, sumZ_single]
    split
    · rename_i hx
      rw [Int.natAbs_mul]
      have t := Nat.mul_le_mul (ha i hi) (hb _ hx)
      exact t
    · decide
  · have he : (fun j => if k = i+j then a i*b j else 0) = (fun _ => (0 : Int)) :=
      funext fun j => ite_eq_right (by omega : k ≠ i+j)
    rw [he, sumZ_zero]
    decide

end Trial
