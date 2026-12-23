import AngleSum.Checker.ChartBoxes
import AngleSum.Checker.ChartModels
import AngleSum.Checker.FaceSpec

/-! Normalized coordinates on an accepted dyadic box. -/
noncomputable section
namespace FejesToth.Charts
open Enclosure Trial

def origin (s : Seg) : ℝ :=
  if face s = 1 then 0 else if face s = 2 then 1 else ((s.lo:ℝ)+s.hi)/2/F

def step (s : Seg) : ℝ :=
  if face s = 1 then (s.hi:ℝ)/F else if face s = 2 then -((F:ℝ)-s.lo)/F
  else ((s.hi:ℝ)-s.lo)/2/F

def value (s : Seg) (t : ℝ) := origin s + step s * t

def Allowed (s : Seg) (t : ℝ) := |t| ≤ 1 ∧ (face s ≠ 0 → 0 ≤ t)

theorem value_model {s : Seg} {d j : ℕ} (hd : d ≤ 45) (e : OnGrid d s)
    (hj : j < 105) (ha : active j = true) :
    Models (coord s j) (fun p => value s (monoAt j p)) := by
  have hle := e.le
  have hhi := e.hi
  obtain ⟨h₁,h₂⟩ := e.even hd
  unfold coord
  split
  · next h =>
    convert arg_model (Nat.zero_le F) hhi hj ha using 1
    ext p
    simp [const,value,origin,step,face,h]
  · next h =>
    split
    · next h' =>
      convert one_model.sub (arg_model (Nat.zero_le F) (show F-s.lo ≤ F by omega) hj ha) using 1
      ext p
      simp [const,value,origin,step,face,h,h',Nat.cast_sub (show s.lo ≤ F by omega)]
      ring
    · next h' =>
      convert arg_model (show (s.lo+s.hi)/2 ≤ F by omega)
        (show (s.hi-s.lo)/2 ≤ F by omega) hj ha using 1
      ext p
      have ea : (((s.lo+s.hi)/2 : ℕ):ℝ) * 2 = (s.lo:ℝ)+s.hi := by
        exact_mod_cast (Nat.div_mul_cancel (dvd_add h₁ h₂))
      have eb : (((s.hi-s.lo)/2 : ℕ):ℝ) * 2 = (s.hi:ℝ)-s.lo := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_sub h₂ h₁))
      simp [const,value,origin,step,face,h,h',← ea,← eb]

theorem value_range {s : Seg} {d : ℕ} (e : OnGrid d s) {t : ℝ} (ht : Allowed s t) :
    value s t ∈ Set.Icc (0:ℝ) 1 := by
  have hl : (0:ℝ) ≤ s.lo := by positivity
  have hm : (s.lo:ℝ) ≤ s.hi := by exact_mod_cast e.le
  have hh : (s.hi:ℝ) ≤ F := by exact_mod_cast e.hi
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (show (-1 ≤ t ∧ t ≤ 1) ∧ (face s ≠ 0 → 0 ≤ t)
    from ⟨abs_le.mp ht.1,ht.2⟩)
  unfold value origin step
  have hf := Fpos
  split_ifs with a b
  · have h₀ := h₃ (by omega)
    rw [zero_add,Set.mem_Icc,div_mul_eq_mul_div]
    constructor
    · positivity
    · rw [div_le_one hf]; nlinarith
  · have h₀ := h₃ (by omega)
    rw [Set.mem_Icc,div_mul_eq_mul_div]
    constructor <;> field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr (hm.trans hh)) h₀,
      mul_nonneg (sub_nonneg.mpr (hm.trans hh)) (sub_nonneg.mpr h₂)]
  · rw [Set.mem_Icc]
    constructor <;> field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ 1+t by linarith),mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₂)]

theorem value_surj {s : Seg} {x : ℝ} (hx : InSeg s x) :
    ∃ t, Allowed s t ∧ value s t = x := by
  obtain ⟨t,⟨ht,ht'⟩,ea,eb⟩ :=
    splitMass (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  have hf := Fpos
  by_cases h₁ : s.lo = 0
  · refine ⟨t,⟨by rw [abs_of_nonneg ht]; exact ht',fun _ => ht⟩,?_⟩
    simp [value,origin,step,face,h₁]
    field_simp
    simp only [h₁,Nat.cast_zero] at eb
    linarith
  by_cases h₂ : s.hi = F
  · refine ⟨1-t,⟨by rw [abs_le]; constructor <;> linarith,fun _ => by linarith⟩,?_⟩
    simp [value,origin,step,face,h₁,h₂]
    field_simp
    rw [h₂] at ea
    linarith
  refine ⟨2*t-1,⟨by rw [abs_le]; constructor <;> linarith,by simp [face,h₁,h₂]⟩,?_⟩
  simp [value,origin,step,face,h₁,h₂]
  field_simp
  linarith

def realChart (i : ℕ) (b : Box) (p : Pt) :=
  Charts.chart i (value b.x p.1) (value b.y p.2.1) (value b.z p.2.2)

def packedChart (i : ℕ) (b : Box) :=
  Trial.chart i (coord b.x 21) (coord b.y 22) (coord b.z 26)

theorem box_model {i d : ℕ} {b : Box} (hd : d ≤ 45) (e : Grid d b) :
    ChartModel (packedChart i b) (realChart i b) := by
  have hx := value_model hd e.1 (by decide : 21 < 105) (by decide)
  have hy := value_model hd e.2.1 (by decide : 22 < 105) (by decide)
  have hz := value_model hd e.2.2 (by decide : 26 < 105) (by decide)
  simp [monoAt,mon,xDeg,yDeg,zDeg] at hx hy hz
  exact chart_model i hx hy hz

def boxFaces (i : ℕ) (pos : Bool) (b : Box) := faces i pos (face b.x) (face b.y) (face b.z)
def boxSlack (i : ℕ) (pos : Bool) (b : Box) : Fn := fun p => Charts.slack i pos (realChart i b p)

def Cancellations : Prop := ∀ {i d : ℕ} {pos : Bool} {b : Box},
  i < 7 → (i = 3 → pos = false) → Grid d b →
    (boxFaces i pos b).Zeros (boxSlack i pos b)

theorem soundness_of (signRule : PassesRule) (zeros : Cancellations) : Soundness := by
  intro roots
  apply certified_I
  intro i hi pos hp x y z h
  obtain ⟨n,m,ok,ex,ey,ez⟩ := covered_leaf (roots i hi pos hp) (by decide) (in_start hi h)
  obtain ⟨a,⟨ha,ha'⟩,ea⟩ := value_surj ex
  obtain ⟨b,⟨hb,hb'⟩,eb⟩ := value_surj ey
  obtain ⟨c,⟨hc,hc'⟩,ec⟩ := value_surj ez
  let B := decode i m n
  have hin : Inward (face B.x) (face B.y) (face B.z) (a,b,c) :=
    ⟨⟨ha,hb,hc⟩,ha',hb',hc'⟩
  have he : realChart i B (a,b,c) = Charts.chart i x y z := by
    simp only [realChart,B,ea,eb,ec]
  dsimp only
  rw [← he]
  obtain ⟨hd,ok'⟩ := Bool.and_eq_true_iff.mp ok
  have hn : n ≤ 45 := of_decide_eq_true hd
  have g : Grid n B := grid hi hn
  have hm := box_model (i := i) hn g
  rcases Bool.or_eq_true_iff.mp ok' with he'|he'
  · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he'
    obtain ⟨hi',hp'⟩ := Bool.and_eq_true_iff.mp h₁
    exact Or.inl ⟨eq_of_beq hi',hp',hm.exclude h₂ hin.1⟩
  · exact Or.inr (signRule (hm.slack i pos) he' hin (zeros hi hp g))

end FejesToth.Charts
