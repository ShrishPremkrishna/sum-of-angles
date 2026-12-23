import AngleSum.AllMeasures.Kernels

/-! Decomposition at one pivot. The only term needing nonnegative
sample masses is the projected angle term, with multiplier ell. -/
noncomputable section
namespace FejesToth.AllMeasures
open Real

def upper (F b : ℝ) := b + F/2*D b
def mid (F G b : ℝ) := 1-b-(3*F+G)/2*D b
def adj (G L b : ℝ) := ell b - L/G*D b
def odd (p : Endpt) (b c r t : ℝ) := C p.f b c*((1-p.rho)*r+p.rho*t)
def oddMix (s b c r t : ℝ) := mix s (odd low b c r t) (odd high b c r t)
def penalty (n F G H : ℝ) := F*(F+G)/2 + (n-1)*H
def remCoef (n G H L : ℝ) := n*H - (1-G)*L^2/G

variable {n s F G A H L : ℝ}

private theorem expand (v : Valid n s F G A H L) (b c r : ℝ) :
    interp s b c r =
      (1-r^2)*even F G A b c + r^2*(1/2+(S F b c+P F b c)/2-F/2*(D b+D c)) +
      (1-G)*ell b*ell c*(|arcsin r / h|-r^2) + oddMix s b c r (arcsin r/h) := by
  rw [v.hf,v.hg,v.ha]
  unfold interp kernel oddMix odd even S P weight mix
  ring

private theorem constant_part (v : Valid n s F G A H L) (hn : 0 < n) (b c : ℝ) :
    even F G A b c =
      upper F b*upper F c + ((1-upper F b)*(1-upper F c)-mid F G b*mid F G c)/n -
        H*D b*D c := by
  rw [v.heta]
  apply mul_left_cancel₀ hn.ne'
  rw [mul_sub n, mul_add n, mul_div_cancel₀ _ hn.ne']
  unfold even upper mid
  linear_combination
    (D b*(1-c)+D c*(1-b)-(2*F+G/2)*D b*D c)/2 * v.he

private theorem quadratic_part (v : Valid n s F G A H L) (b c : ℝ) :
    1/2+(S F b c+P F b c)/2-F/2*(D b+D c) = even F G A b c +
      mid F G b*mid F G c + n*H*D b*D c + bracket F (penalty n F G H) b c := by
  rw [v.heta]
  unfold bracket even mid weight penalty
  ring

private theorem split_weights (v : Valid n s F G A H L) (b c : ℝ) :
    (1-G)*ell b*ell c + G*adj G L b*adj G L c + remCoef n G H L*D b*D c =
    mid F G b*mid F G c + n*H*D b*D c := by
  have hm (z : ℝ) : mid F G z = ell z - L*D z := by rw [v.hl]; unfold ell mid; ring
  rw [hm,hm]
  have hg := v.pos
  unfold adj remCoef
  field_simp
  ring

theorem split_kernel (v : Valid n s F G A H L) (hn : 0 < n) (b c r : ℝ) :
    interp s b c r =
      upper F b*upper F c + (1-upper F b)*(1-upper F c)/n +
      (1-G)*(ell b*ell c*(|arcsin r/h|-1/n)) +
      G*(adj G L b*adj G L c*(r^2-1/n)) +
      remCoef n G H L*(D b*D c*(r^2-1/n)) +
      bracket F (penalty n F G H) b c*r^2 + oddMix s b c r (arcsin r/h) := by
  rw [expand v,quadratic_part v,constant_part v hn]
  have hs := split_weights v b c
  field_simp
  linear_combination (1-n*r^2)*hs

end FejesToth.AllMeasures
