import AngleSum.Checker.FaceSpec

namespace Enclosure
open Trial
noncomputable section

namespace FaceData
structure Valid (d : FaceData) : Prop where
  a : d.a ≤ 1
  b : d.b ≤ 1
  c : d.c ≤ 1
  x : d.a = 1 → d.X ≠ 0
  y : d.b = 1 → d.Y ≠ 0
  z : d.c = 1 → d.Z ≠ 0
  masks : d.mask = 0 ∨ (d.mask = 3 ∧ d.X ≠ 0 ∧ d.Y ≠ 0) ∨
    (d.mask = 5 ∧ d.X ≠ 0 ∧ d.Z ≠ 0) ∨
    (d.mask = 7 ∧ d.X ≠ 0 ∧ d.Y ≠ 0 ∧ d.Z ≠ 0)

end FaceData

theorem faces_valid (i : ℕ) (pos : Bool) (X Y Z : ℕ) :
    (faces i pos X Y Z).Valid := by
  constructor
  · simp only [faces]; cases (X == 1) <;> decide
  · exact Bool.toNat_le _
  · exact Bool.toNat_le _
  · simp [faces]; omega
  · simp [faces]; grind
  · simp [faces]; grind
  · simp only [faces, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> grind

namespace FaceData
variable {d : FaceData} {p : Pt} {t : ℝ}

theorem inward_ray (hp : Inward d.X d.Y d.Z p) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Inward d.X d.Y d.Z (d.ray p t) := by
  have h {v : ℝ} (hv : |v| ≤ 1) : |t*v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hv
  obtain ⟨⟨hx,hy,hz⟩,hX,hY,hZ⟩ := hp
  simp only [Inward, cube, ray]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · split; exacts [h hx, hx]
  · split; exacts [h hy, hy]
  · split; exacts [h hz, hz]
  · intro e; split; exacts [mul_nonneg ht (hX e), hX e]
  · intro e; split; exacts [mul_nonneg ht (hY e), hY e]
  · intro e; split; exacts [mul_nonneg ht (hZ e), hZ e]

theorem ray_mon (d : FaceData) (p : Pt) (t : ℝ) (i j k : ℕ) :
    mon i j k (d.ray p t) = t^d.degree i j k * mon i j k p := by
  simp only [mon, ray, degree, pow_add]
  split_ifs <;> simp only [mul_pow, pow_zero] <;> ring

theorem degree_add (d : FaceData) (i j k : ℕ) :
    d.degree (d.a+i) (d.b+j) (d.c+k) = d.degree d.a d.b d.c + d.degree i j k := by
  unfold degree
  split_ifs <;> omega

end FaceData
end
end Enclosure
