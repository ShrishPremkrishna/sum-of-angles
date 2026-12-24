import AngleSum.Sharp.Kernel
import AngleSum.Sharp.Trial
import AngleSum.AllMeasures.Branch

/-! The analytic formula on each chart is that of `AllMeasures.Branch` plus a term of finite rank,
which vanishes with its first derivatives wherever the inequality is an equality. The integer test
of `Trial.Sharp` encloses this formula. -/
noncomputable section
namespace FejesToth.Sharp
open Real FejesToth.Charts Enclosure AllMeasures.Verify

/-- The old kernel with the same f and g that agrees with `top` up to finite rank. -/
def base : AllMeasures.Endpt := ⟨43/50, 43/900, 2501/38750, 5178883/9000000⟩

def cubic (b : ℝ) := -4*(cos (π*b)*sin (π*b)^2)

theorem G_cubic (b : ℝ) : G b = cubic b := by
  unfold G cubic
  rw [cos_three_mul]
  linear_combination 4*cos (π*b)*sin_sq_add_cos_sq (π*b)

def w1 : ℝ := 857/900*(11/20) - 486164/1000000
def w2 : ℝ := 249114/1000000 - 857/900*(11/20)^2
def r2 : ℝ := 47211151/1000000 + 2501/38750*(43/100)

/-- The three parts of the finite rank term. They multiply 1-r², |t|-r² and t-r. -/
def ex (b c : ℝ) := 3581/1000000*(D b*G c+G b*D c) + 338/1000000*(G b*G c)
def ew (b c : ℝ) := w1*((1-b)*D c+D b*(1-c)) + w2*(D b*D c)
def er (b c : ℝ) := 685039934/1000000*(q b*q c) + -179835017/1000000*(q b*s c+s b*q c) + r2*(s b*s c)

def extra (b c t : ℝ) (flipOdd flipT : Bool) :=
  let r := sin (h*t)
  ew b c*((if flipT then -t else t)-r^2) - (1-r^2)*ex b c +
    (if flipOdd then -(er b c*(t-r)) else er b c*(t-r))

def full (b c t : ℝ) (flipP flipOdd flipT : Bool) :=
  analytic base b c t flipP flipOdd flipT + extra b c t flipOdd flipT

def gap (i : ℕ) (pos : Bool) (v : Ch) : ℝ :=
  v.a + v.b + v.c -
    full v.b v.c v.t₀ (i >= 4) false (!pos) -
    full v.a v.c v.t₁ (i >= 5) (i == 3) false -
    full v.a v.b v.t₂ (i >= 6) (i == 3) false

/-! What the integer program computes. -/

def quick (b c t : ℝ) (flipP flipOdd flipT : Bool) :=
  let u := 1-b-c
  let S := 1/2-c+b
  let P := (if flipP then -u else u) - 1/2
  let r := sin (h*t)
  let Q := r^2
  let proj := if flipT then -t else t
  let hF := 1/2*(1+43/50)
  let hf := 1/2*(43/50)
  let T := D b*D c
  let ss := s b*s c
  let C := hF*(S-P) - hf*ss
  let R := 120048/1000000*(1/2*(S-P)) + 685039934/1000000*(q b*q c) +
    -179835017/1000000*(q b*s c+s b*q c) + 47211151/1000000*ss
  let E := b*c+1/2*(43/900)*(D b+D c)+1/2*(43/50-43/900)*(b*D c+c*D b)+ -2187967/5062500*T
    - 3581/1000000*(D b*cubic c+cubic b*D c) - 338/1000000*(cubic b*cubic c)
  let W := (1-43/900)*((1-b)*(1-c)) - 486164/1000000*((1-b)*D c+D b*(1-c)) + 249114/1000000*T
  let odd := C*r+R*(t-r)
  (1-Q)*E + Q*(1/2+hF*(S+P)-hf*(cos (π*b)*cos (π*c))-hf*(D b+D c)) + W*(proj-Q) +
    (if flipOdd then -odd else odd)

private theorem weight_shift (F b c : ℝ) :
    AllMeasures.weight F (1-c+b) = (1+F)*(1/2-c+b) - F/2*(cos (π*b)*cos (π*c)+sin (π*b)*sin (π*c)) := by
  unfold AllMeasures.weight
  rw [D_cos, show π*(1-c+b) = π-(π*c-π*b) by ring, cos_pi_sub, cos_sub]
  ring

private theorem weight_flip (F b c : ℝ) (fp : Bool) :
    AllMeasures.weight F (if fp then -(1-b-c) else 1-b-c) =
      (1+F)*((if fp then -(1-b-c) else 1-b-c)-1/2) -
        F/2*(cos (π*b)*cos (π*c)-sin (π*b)*sin (π*c)) := by
  have e : cos (π*(if fp then -(1-b-c) else 1-b-c)) =
      -(cos (π*b)*cos (π*c)-sin (π*b)*sin (π*c)) := by
    have e' : cos (π*(1-b-c)) = -(cos (π*b)*cos (π*c)-sin (π*b)*sin (π*c)) := by
      rw [show π*(1-b-c) = π-(π*b+π*c) by ring, cos_pi_sub, cos_add]
    cases fp
    · exact e'
    · simpa only [↓reduceIte, mul_neg, cos_neg] using e'
  unfold AllMeasures.weight
  rw [D_cos, e]
  ring

theorem quick_eq (b c t : ℝ) (fp fo ft : Bool) : quick b c t fp fo ft = full b c t fp fo ft := by
  unfold quick full analytic extra ex ew er AllMeasures.Verify.base
  simp only [weight_shift, weight_flip, G_cubic, base, AllMeasures.ell, s, w1, w2, r2]
  cases fo <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem full_eq {b c t r : ℝ} {fp fo ft : Bool} (hbc : b ≤ c)
    (ep : (if fp then -(1-b-c) else 1-b-c) = |1-b-c|)
    (et : (if ft then -t else t) = |t|) (ht : t = arcsin r/h) (hr : |r| ≤ 1) :
    full b c t fp fo ft = top.kernel b c (if fo then -r else r) := by
  have es : AllMeasures.weight (43/50) (1-c+b) = AllMeasures.S (43/50) b c := by
    rw [AllMeasures.S,abs_of_nonpos (sub_nonpos.mpr hbc),show 1 - -(b-c) = 1-c+b by ring]
  have er' : sin (h*t) = r := by
    rw [ht,mul_div_cancel₀ _ hpos.ne',sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
  have eC := cross_C (43/50) b c
  unfold full analytic extra ex ew er AllMeasures.Verify.base Row.kernel Row.E Row.W Row.R
  simp only [base, top]
  rw [es, ep, et, er', ← AllMeasures.P]
  cases fo <;> simp only [Bool.false_eq_true, ↓reduceIte, ← ht, arcsin_neg, neg_div, abs_neg, neg_sq,
    AllMeasures.ell, w1, w2, r2] <;> unfold AllMeasures.C at eC ⊢
  · linear_combination (2501/38750)*(t-r)*eC
  · linear_combination -(2501/38750)*(t-r)*eC

end FejesToth.Sharp
