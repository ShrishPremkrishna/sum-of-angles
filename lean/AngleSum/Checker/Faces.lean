import AngleSum.Checker.FacePolynomial

namespace Enclosure
open Trial
noncomputable section

namespace FaceData

def good (d : FaceData) (s : T) : Bool :=
  let wins := fun k => decide (d.score s.p k > (s.e:ℤ))
  if d.mask == 0 then wins 0 else
    wins 1 && (d.mask == 5 || wins 2) && (d.mask == 3 || wins 3)

theorem margin_lower {d : FaceData} {p : Pt} {s : T}
    (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (hg : d.good s = true) :
    d.cost p * s.e ≤ mon d.a d.b d.c p * d.groups p (fun n => (d.score s.p n:ℝ)) := by
  rw [cost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (base_nonneg hd hp)
  have hs {n : ℕ} (h : (s.e:ℤ) < d.score s.p n) : (s.e:ℝ) ≤ d.score s.p n := by
    exact_mod_cast h.le
  obtain ⟨_,hX,hY,hZ⟩ := hp
  rcases hd.masks with hm|⟨hm,hx,hy⟩|⟨hm,hx,hz⟩|⟨hm,hx,hy,hz⟩
  all_goals
    simp [good,hm] at hg
    simp [groups,hm,add_mul]
    first | exact hs hg | (gcongr <;> first | solve_by_elim | (apply hs; tauto))

theorem nonneg {d : FaceData} {p : Pt} {s : T} {v : Fn}
    (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (hv : d.Zeros v)
    (hs : Models s v) (ok : s.ok = true) (hg : d.good s = true) : 0 ≤ v p := by
  have hb := (abs_le.mp (limit_bound hd hp hv hs ok)).1
  have hl := (margin_lower hd hp hg).trans (poly_lower hd hp s.p)
  exact nonneg_of_mul_nonneg_right (by linarith : (0:ℝ) ≤ F*v p) Fpos

end FaceData

theorem passes_rule : PassesRule := by
  intro s v i X Y Z pos p hs hpass hp hv
  change (s.ok && (faces i pos X Y Z).good s) = true at hpass
  obtain ⟨hok,hg⟩ := Bool.and_eq_true_iff.mp hpass
  exact FaceData.nonneg (faces_valid i pos X Y Z) hp hv hs hok hg

end
end Enclosure
