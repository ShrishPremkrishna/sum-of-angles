import AngleSum.Checker.ChartCoords
import AngleSum.Checker.ChartJ

/-! Classify the nonempty masks and their required orders. -/
noncomputable section
namespace FejesToth.Charts
open Enclosure Trial Filter Topology

def order (d : FaceData) := d.degree d.a d.b d.c

inductive Corner (i : ℕ) (pos : Bool) (X Y Z : ℕ) : ℕ → ℕ → Prop
  | o : X = 2 → ((i < 2 ∧ Y = 1) ∨ (i = 3 ∧ Y = 2)) →
      (pos = true ∨ i = 3) → Corner i pos X Y Z 3 1
  | o' : X = 2 → i < 2 → Y = 1 → Z = 1 → Corner i pos X Y Z 7 1
  | l : X = 1 → i < 2 → Z = 2 → Corner i pos X Y Z 5 1
  | l4 : X = 1 → i = 4 → Y = 2 → Corner i pos X Y Z 3 1
  | l5 : X = 1 → i = 5 → Y = 2 → Z = 1 → Corner i pos X Y Z 7 1
  | j : X = 1 → i = 6 → Y = 1 → Z = 2 → pos = false → Corner i pos X Y Z 7 2

theorem corner {i X Y Z : ℕ} {pos : Bool} (hm : (faces i pos X Y Z).mask ≠ 0) :
    Corner i pos X Y Z (faces i pos X Y Z).mask (order (faces i pos X Y Z)) := by
  by_cases e : X = 2 ∧ ((i < 2 ∧ Y = 1) ∨ (i = 3 ∧ Y = 2))
  · obtain ⟨rfl,h⟩ := e
    by_cases q : pos = true ∨ i = 3
    · have he := Corner.o (pos := pos) (Z := Z) rfl h q
      rcases h with ⟨hi,rfl⟩|⟨rfl,rfl⟩
      · have hp : pos = true := by rcases q with q|q <;> [exact q;omega]
        simpa [faces,order,FaceData.degree,hi,hp,show i ≠ 6 by omega] using he
      · simpa [faces,order,FaceData.degree] using he
    have h₀ : i ≠ 3 := fun h => q (Or.inr h)
    obtain ⟨hi,rfl⟩ := h.resolve_right (fun h => h₀ h.1)
    have hp : pos = false := Bool.eq_false_iff.mpr fun h => q (Or.inl h)
    have hz : Z = 1 := by simpa [faces,hi,hp,h₀] using hm
    subst Z
    simpa [faces,order,FaceData.degree,hi,hp,h₀,show (i == 6) = false by simp; omega] using
      (Corner.o' (pos := pos) rfl hi rfl rfl)
  have hx : X = 1 := by
    by_contra hn
    simp [faces,hn] at hm
    exact e ⟨hm.1, hm.2.1.imp_left (fun p => ⟨by omega,p.2⟩)⟩
  subst X
  by_cases a : i < 2 ∧ Z = 2
  · obtain ⟨hi,rfl⟩ := a
    simpa [faces,order,FaceData.degree,hi,show i ≠ 6 by omega] using
      (Corner.l (pos := pos) (Y := Y) rfl hi rfl)
  by_cases b : i = 4 ∧ Y = 2
  · obtain ⟨rfl,rfl⟩ := b
    simpa [faces,order,FaceData.degree] using
      (Corner.l4 (pos := pos) (Z := Z) rfl rfl rfl)
  have h : (i = 5 ∧ Y = 2 ∧ Z = 1) ∨ (i = 6 ∧ Y = 1 ∧ Z = 2 ∧ pos = false) := by
    have a' : ¬(i ≤ 1 ∧ Z = 2) := by omega
    simp [faces,a',b,and_assoc] at hm
    tauto
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · simpa [faces,order,FaceData.degree] using (Corner.l5 (pos := pos) rfl rfl rfl rfl)
  · simpa [faces,order,FaceData.degree] using (Corner.j rfl rfl rfl rfl rfl)

theorem ray_jet (s : Seg) (x : ℝ) {a : ℝ} (h : origin s = a) :
    Jet (fun t => value s (t*x)) a (step s*x) := by
  apply ((Jet.const (origin s)).add
    ((Jet.const (step s)).mul (Jet.id.mul (Jet.const x)))).cast
  · simp [h]
  · ring

theorem at_zero {s : Seg} (e : face s = 1) : origin s = 0 := by simp [origin,e]
theorem at_one {s : Seg} (e : face s = 2) : origin s = 1 := by simp [origin,e]

def travel (m : ℕ) (p : Pt) (t : ℝ) : Pt :=
  (if m &&& 1 ≠ 0 then t*p.1 else p.1,
   if m &&& 2 ≠ 0 then t*p.2.1 else p.2.1,
   if m &&& 4 ≠ 0 then t*p.2.2 else p.2.2)

theorem corner_limit {i d m n : ℕ} {pos : Bool} {B : Box} {p : Pt}
    (hp : i = 3 → pos = false) (hg : Grid d B)
    (hin : Inward (face B.x) (face B.y) (face B.z) p)
    (h : Corner i pos (face B.x) (face B.y) (face B.z) m n) :
    Tendsto (fun t : ℝ => boxSlack i pos B (travel m p t) / t^n) (𝓝[>] 0) (𝓝 0) := by
  cases h with
  | o hx hy he =>
    have hi : i < 2 ∨ i = 3 := hy.imp And.left And.left
    have ey : origin B.y = if i = 3 then 1 else 0 := by
      rcases hy with ⟨hi,hy⟩|⟨rfl,hy⟩
      · simp [at_zero hy,show i ≠ 3 by omega]
      · simp [at_one hy]
    have e := orthogonal (pos := pos) hi hp (ray_jet _ p.1 (at_one hx))
      (ray_jet _ p.2.1 ey) (Jet.const (value B.z p.2.2))
      (by intro h' hi'; rcases he with he|he <;> [simp [he] at h';omega])
    simpa only [pow_one] using! e.lim
  | o' hx hi hy hz =>
    have e := orthogonal (i := i) (pos := pos) (Or.inl hi) hp
      (ray_jet _ p.1 (at_one hx)) (ray_jet B.y p.2.1 (by simp [at_zero hy,show i ≠ 3 by omega]))
      (ray_jet _ p.2.2 (at_zero hz)) (fun _ _ => rfl)
    simpa only [pow_one] using! e.lim
  | l hx hi hz =>
    have hy := value_range hg.2.1 (t := p.2.1) ⟨hin.1.2.1,hin.2.2.1⟩
    have e := repeated01 (pos := pos) hi (ray_jet _ p.1 (at_zero hx))
      (Jet.const (value B.y p.2.1)) (ray_jet _ p.2.2 (at_one hz)) hy.2
    simpa only [pow_one] using! e.lim
  | l4 hx hi hy =>
    subst i
    have e := repeated4 (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (Jet.const (value B.z p.2.2))
    simpa only [pow_one] using! e.lim
  | l5 hx hi hy hz =>
    subst i
    have e := repeated5 (pos := pos) (ray_jet _ p.1 (at_zero hx))
      (ray_jet _ p.2.1 (at_one hy)) (ray_jet _ p.2.2 (at_zero hz))
    simpa only [pow_one] using! e.lim
  | j hx hi hy hz he =>
    subst i pos
    exact triple (ray_jet _ p.1 (at_zero hx)) (ray_jet _ p.2.1 (at_zero hy))
      (ray_jet _ p.2.2 (at_one hz))

theorem cancellations : Cancellations := by
  intro i d pos b hi hp hg
  constructor
  · intro p _ hx he
    have hx' : face b.x = 1 := by simpa [boxFaces,faces] using hx
    have e : value b.x p.1 = 0 := by simp [value,he,at_zero hx']
    rw [boxSlack,realChart,e]
    exact x_zero i hi pos _ _
  · intro p hin hy he
    have hy' : ((i < 2 ∧ face b.y = 1) ∨ (i = 3 ∧ face b.y = 2)) ∨
        (2 ≤ i ∧ face b.y = 1 ∧ pos = false) := by
      simpa [boxFaces,faces,and_assoc] using hy
    rw [boxSlack,realChart]
    rcases hy' with h|⟨h,hy',rfl⟩
    · apply perp pos (value_range hg.1 ⟨hin.1.1,hin.2.1⟩)
      rcases h with ⟨h,hy'⟩|⟨h,hy'⟩
      · exact Or.inl ⟨h,by simp [value,he,at_zero hy']⟩
      · exact Or.inr ⟨h,by simp [value,he,at_one hy']⟩
    · rw [show value b.y p.2.1 = 0 by simp [value,he,at_zero hy']]
      exact y_zero i h hi _ _
  · intro p _ hz he
    obtain ⟨rfl,hz'⟩ : i = 6 ∧ face b.z = 1 := by simpa [boxFaces,faces] using hz
    rw [boxSlack,realChart,show value b.z p.2.2 = 0 by simp [value,he,at_zero hz']]
    exact z_zero pos _ _
  · intro hm p hin
    exact corner_limit hp hg hin (corner hm)

end FejesToth.Charts
