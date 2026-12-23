import AngleSum.Checker.Atan
import AngleSum.Checker.Roots
import AngleSum.ThreeLine

namespace Enclosure
open Trial Real
noncomputable section

variable {s a b : T} {v x y : Fn}

theorem Models.times4 (hs : Models s v) :
    Models (Trial.times4 s) (fun p => 4*v p) := by
  convert (hs.add hs).add (hs.add hs) using 1
  · rfl
  ext p
  simp only [Pi.add_apply]
  ring

theorem Models.slope (hs : Models s v) (ha : Models a x) (hb : Models b y) :
    Models (Trial.slope s a b)
      (fun p => 1 - 4/π * arctan (v p * √(4*x p) * (√(4*y p))⁻¹)) :=
  one_model.sub (fourPi_model.mul ((hs.mul ha.times4.sqrt).mul hb.times4.invSqrt).atanT)

theorem Models.sq (hs : Models s v) :
    Models (Trial.sq s) (fun p => v p ^ 2) := by
  simpa only [pow_two, Trial.sq] using (show Models (s*s) (fun p => v p*v p) from hs.mul hs)

theorem half_model : Models half (const (1/2)) := by
  apply scalar_model
  norm_num [show F = 18446744073709551616 by decide]

theorem quarter_model : Models quarter (const (1/4)) := by
  apply scalar_model
  norm_num [show F = 18446744073709551616 by decide]

theorem Models.delta (hs : Models s v) :
    Models (Trial.delta s) (fun p => FejesToth.D (v p)) :=
  hs.sub (halfPi_model.mul hs).sin.sq

theorem Models.weight (hs : Models s v) :
    Models (Trial.weight s) (fun p => FejesToth.w (v p)) := by
  convert (hs.sub half_model).add ((rat_model 1 (by decide : 0 < 5)).mul hs.delta) using 1
  · rfl
  ext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, const, FejesToth.w,
    FejesToth.J, FejesToth.f, FejesToth.lam, FejesToth.D]
  push_cast
  ring

theorem Models.u (hs : Models s v) :
    Models (Trial.u s) (fun p => FejesToth.u (v p)) := by
  convert hs.sub ((rat_model 1 (by decide : 0 < 10)).mul hs.delta) using 1
  · rfl
  ext p
  simp only [Pi.sub_apply, Pi.mul_apply, const, FejesToth.u,
    FejesToth.J, FejesToth.f, FejesToth.lam, FejesToth.D]
  push_cast
  ring

theorem Models.l (hs : Models s v) :
    Models (Trial.l s) (fun p => FejesToth.l (v p)) := by
  convert (one_model.sub hs).sub (half_model.mul hs.delta) using 1
  · rfl
  ext p
  simp only [Pi.sub_apply, Pi.mul_apply, const, FejesToth.l,
    FejesToth.J, FejesToth.f, FejesToth.lam, FejesToth.D]
  ring

theorem Models.target (hs : Models s v) :
    Models (Trial.target s) (fun p => FejesToth.J (v p)) := by
  convert hs.sub ((rat_model 2 (by decide : 0 < 5)).mul hs.delta) using 1
  · rfl
  ext p
  simp only [Pi.sub_apply, Pi.mul_apply, const, FejesToth.J,
    FejesToth.lam, FejesToth.D]
  push_cast
  ring

end
end Enclosure
