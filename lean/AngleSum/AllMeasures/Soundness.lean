import AngleSum.AllMeasures.Interpret
import AngleSum.AllMeasures.Corners
import AngleSum.AllMeasures.Second
import AngleSum.Checker.ChartMasks
import AngleSum.Checker.Faces

noncomputable section
namespace FejesToth.AllMeasures.Verify
open Enclosure Trial Filter Topology FejesToth.Charts

theorem gap_limit (r : Endpt) {i d m n : ℕ} {pos : Bool} {B : Box} {p : Pt}
    (hp : i = 3 → pos = false) (hg : Grid d B)
    (hin : Inward (face B.x) (face B.y) (face B.z) p)
    (h : Corner i pos (face B.x) (face B.y) (face B.z) m n) :
    Tendsto (fun t : ℝ => boxGap r i pos B (travel m p t) / t^n) (𝓝[>] 0) (𝓝 0) := by
  cases h with
  | o hx hy he =>
    have hi : i < 2 ∨ i = 3 := hy.imp And.left And.left
    have ey : origin B.y = if i = 3 then 1 else 0 := by
      rcases hy with ⟨hi,hy⟩|⟨rfl,hy⟩
      · simp [at_zero hy,show i ≠ 3 by omega]
      · simp [at_one hy]
    have e := orthogonal_corner r (pos := pos) hi hp (ray_jet _ p.1 (at_one hx))
      (ray_jet _ p.2.1 ey) (Jet.const (value B.z p.2.2))
      (by intro h' hi'; rcases he with he|he <;> [simp [he] at h';omega])
    simpa only [pow_one] using! e.lim
  | o' hx hi hy hz =>
    have e := orthogonal_corner r (i := i) (pos := pos) (Or.inl hi) hp
      (ray_jet _ p.1 (at_one hx)) (ray_jet B.y p.2.1 (by simp [at_zero hy,show i ≠ 3 by omega]))
      (ray_jet _ p.2.2 (at_zero hz)) (fun _ _ => rfl)
    simpa only [pow_one] using! e.lim
  | l hx hi hz =>
    have hy := value_range hg.2.1 (t := p.2.1) ⟨hin.1.2.1,hin.2.2.1⟩
    have e := repeated_corner01 r (pos := pos) hi (ray_jet _ p.1 (at_zero hx))
      (Jet.const (value B.y p.2.1)) (ray_jet _ p.2.2 (at_one hz)) hy.2
    simpa only [pow_one] using! e.lim
  | l4 hx hi hy =>
    subst i
    have e := repeated_corner4 r (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (Jet.const (value B.z p.2.2))
    simpa only [pow_one] using! e.lim
  | l5 hx hi hy hz =>
    subst i
    have e := repeated_corner5 r (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (ray_jet _ p.2.2 (at_zero hz))
    simpa only [pow_one] using! e.lim
  | j hx hi hy hz he =>
    subst i pos
    exact triple_corner r (ray_jet _ p.1 (at_zero hx)) (ray_jet _ p.2.1 (at_zero hy))
      (ray_jet _ p.2.2 (at_one hz))

theorem zeros (r : Endpt) : Zeros r := by
  intro i d pos b hi hp hg
  constructor
  · intro p _ hx he
    have hx' : face b.x = 1 := by simpa [boxFaces,faces] using hx
    have e : value b.x p.1 = 0 := by simp [value,he,at_zero hx']
    rw [boxGap,realChart,e]
    exact x_face i hi pos _ _
  · intro p hin hy he
    have hy' : ((i < 2 ∧ face b.y = 1) ∨ (i = 3 ∧ face b.y = 2)) ∨
        (2 ≤ i ∧ face b.y = 1 ∧ pos = false) := by
      simpa [boxFaces,faces,and_assoc] using hy
    rw [boxGap,realChart]
    rcases hy' with h|⟨h,hy',rfl⟩
    · apply perpendicular pos (value_range hg.1 ⟨hin.1.1,hin.2.1⟩)
      rcases h with ⟨h,hy'⟩|⟨h,hy'⟩
      · exact Or.inl ⟨h,by simp [value,he,at_zero hy']⟩
      · exact Or.inr ⟨h,by simp [value,he,at_one hy']⟩
    · rw [show value b.y p.2.1 = 0 by simp [value,he,at_zero hy']]
      exact y_face i h hi _ _
  · intro p _ hz he
    obtain ⟨rfl,hz'⟩ : i = 6 ∧ face b.z = 1 := by simpa [boxFaces,faces] using hz
    rw [boxGap,realChart,show value b.z p.2.2 = 0 by simp [value,he,at_zero hz']]
    exact z_face pos _ _
  · intro hm p hin
    exact gap_limit r hp hg hin (corner hm)


theorem soundness (e : Bool) (hr : Roots e) : Slack (if e then 1 else 0) :=
  endpoint_slack e (real_check passes_rule (zeros _) hr)
end FejesToth.AllMeasures.Verify
