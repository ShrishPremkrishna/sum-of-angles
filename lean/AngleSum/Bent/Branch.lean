import AngleSum.Bent.Kernel
import AngleSum.Bent.Trial
import AngleSum.Sharp.Branch

/-! The analytic formula on each chart is that of `AllMeasures.Branch` plus a term of finite rank,
which vanishes with its first derivatives wherever the inequality is an equality. The integer test
of `Trial.Bent` encloses this formula. -/
noncomputable section
namespace FejesToth.Bent
open Real FejesToth.Charts Enclosure AllMeasures.Verify
open Sharp (G q s cubic G_cubic S0 D_cos cross_C)

/-- The old kernel with the same f and g that agrees with `top` up to finite rank. -/
def base : AllMeasures.Endpt :=
  ⟨21/20, 21/730, 478563/2050000, (21/20)^2/4-21/20*(21/730)-(21/730)^2/4-204299503/333062500⟩

/-! The three parts of the finite rank term. They multiply 1-r², |t|-r² and t-r. -/
def ex (b c : ℝ) := form D G U 0 top.x12 top.x13 top.x22 top.x23 top.x33 b c
def ew (b c : ℝ) := (709/730*(11/20)-top.w1)*((1-b)*D c+D b*(1-c)) + -top.w2*((1-b)*G c+G b*(1-c)) +
  -top.w3*((1-b)*U c+U b*(1-c)) +
  form D G U (top.w11-709/730*(11/20)^2) top.w12 top.w13 top.w22 top.w23 top.w33 b c
def er (b c : ℝ) :=
  form q s V top.r11 top.r12 top.r13 (top.r22+478563/2050000*(21/40)) top.r23 top.r33 b c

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

def mil (n : ℝ) := n/1000000

/-- The quadratic form applied to one side. -/
def row (m₁ m₂ m₃ x y z : ℝ) := m₁*x + m₂*y + m₃*z

def quick (b c t : ℝ) (flipP flipOdd flipT : Bool) :=
  let u := 1-b-c
  let S := 1/2-c+b
  let P := (if flipP then -u else u) - 1/2
  let r := sin (h*t)
  let Q := r^2
  let proj := if flipT then -t else t
  let C := 41/40*(S-P) - 21/40*(s b*s c)
  let R := 478563/1000000*(1/2*(S-P)) +
    ((1340941017/1000000*q b + -327192895/1000000*s b + -454317627/1000000*V b)*q c +
     (-327192895/1000000*q b + 80191561/1000000*s b + 104162222/1000000*V b)*s c +
     (-454317627/1000000*q b + 104162222/1000000*s b + 209577317/1000000*V b)*V c)
  let E := b*c + D b*(21/1460+1491/2920*c) +
    ((204299503/333062500*D b - -74835/1000000*cubic b - 1312878/1000000*U b + (21/1460+1491/2920*b))*D c +
     -(-74835/1000000*D b + -7106/1000000*cubic b + 216453/1000000*U b)*cubic c +
     -(1312878/1000000*D b + 216453/1000000*cubic b + -1136105/1000000*U b)*U c)
  let L₁ := fun b => 1-b + 844375/1000000*D b + 68331/1000000*cubic b - U b
  let L₂ := fun b => 1-b - 635535/1000000*D b + 16954/1000000*cubic b - U b
  let L₃ := fun b => 1-b - D b + 58485/1000000*cubic b + 1532461/1000000*U b
  let W := 58812/1000000*L₁ b*L₁ c + 394186/1000000*L₂ b*L₂ c + 18915573/36500000*L₃ b*L₃ c
  let odd := C*r+R*(t-r)
  (1-Q)*E + Q*(1/2+41/40*(S+P)-21/40*(cos (π*b)*cos (π*c)+(D b+D c))) + W*(proj-Q) +
    (if flipOdd then -odd else odd)

theorem weight_shift (F b c : ℝ) :
    AllMeasures.weight F (1-c+b) = (1+F)*(1/2-c+b) - F/2*(cos (π*b)*cos (π*c)+sin (π*b)*sin (π*c)) := by
  unfold AllMeasures.weight
  rw [D_cos, show π*(1-c+b) = π-(π*c-π*b) by ring, cos_pi_sub, cos_sub]
  ring

theorem weight_flip (F b c : ℝ) (fp : Bool) :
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
  unfold quick full analytic extra ex ew er form AllMeasures.Verify.base
  simp only [weight_shift, weight_flip, G_cubic, base, AllMeasures.ell, s, top, o1, o2, o3]
  cases fo <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem full_eq {b c t r : ℝ} {fp fo ft : Bool} (hbc : b ≤ c)
    (ep : (if fp then -(1-b-c) else 1-b-c) = |1-b-c|)
    (et : (if ft then -t else t) = |t|) (ht : t = arcsin r/h) (hr : |r| ≤ 1) :
    full b c t fp fo ft = top.kernel b c (if fo then -r else r) := by
  have es : AllMeasures.weight (21/20) (1-c+b) = AllMeasures.S (21/20) b c := by
    rw [AllMeasures.S,abs_of_nonpos (sub_nonpos.mpr hbc),show 1 - -(b-c) = 1-c+b by ring]
  have er' : sin (h*t) = r := by
    rw [ht,mul_div_cancel₀ _ hpos.ne',sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
  have eC := cross_C (21/20) b c
  have ef : top.f = 21/20 := rfl
  have eg : top.g = 21/730 := rfl
  have eA : top.A = 204299503/333062500 := rfl
  have ea : top.a = 478563/1000000 := rfl
  unfold full analytic extra ex ew er AllMeasures.Verify.base Row.kernel Row.E Row.W Row.R form
  simp only [base, ef, eg, eA, ea]
  rw [es, ep, et, er', ← AllMeasures.P]
  cases fo <;> simp only [Bool.false_eq_true, ↓reduceIte, ← ht, arcsin_neg, neg_div, abs_neg, neg_sq,
    AllMeasures.ell] <;> unfold AllMeasures.C at eC ⊢
  · linear_combination (478563/2050000)*(t-r)*eC
  · linear_combination -(478563/2050000)*(t-r)*eC

end FejesToth.Bent
