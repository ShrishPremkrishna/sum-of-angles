import AngleSum.Checker.FaceBounds

namespace Enclosure.FaceData
open Trial DyadicPack Finset
noncomputable section

abbrev Exp := ℕ × ℕ × ℕ
def terms := monomials.toFinset
def slot (r : Exp) := 21*r.1 + 22*r.2.1 + 26*r.2.2
def exps (n : ℕ) : Exp := (xDeg n,yDeg n,zDeg n)

theorem distinct : monomials.Nodup := by decide +kernel

theorem slot_table (r : Exp) (hr : r ∈ terms) :
    slot r < 105 ∧ active (slot r) = true ∧ exps (slot r) = r := by
  have h : monomials.all (fun s => decide (slot s < 105 ∧ active (slot s) = true ∧
      exps (slot s) = s)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_toFinset.mp hr))

theorem slot_image : terms.image slot = lanes.filter (fun n => active n = true) := by
  decide +kernel

theorem decode_terms {s : T} {a : Word} (ha : Encodes s a) :
    decodePoly a = ∑ r ∈ terms,
      (coeff s.p (slot r):ℝ) • mon r.1 r.2.1 r.2.2 := by
  have hinj : Set.InjOn slot terms := by
    intro i hi j hj he
    exact (slot_table i hi).2.2.symm.trans
      ((congrArg exps he).trans (slot_table j hj).2.2)
  unfold decodePoly
  rw [← sum_subset (filter_subset (fun n => active n = true) lanes) (by
    intro i hi h
    have ho : active i = false := by simpa [hi] using h
    rw [val_inactive ha.tight (mem_range.mp hi) ho, Int.cast_zero, zero_smul]),
    ← slot_image, sum_image hinj]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hlt,ho,he⟩ := slot_table r hr
  have hm : monoAt (slot r) = mon r.1 r.2.1 r.2.2 :=
    congrArg (fun q : Exp => mon q.1 q.2.1 q.2.2) he
  rw [hm, ha.word, coeff_eq ha.tight hlt, Trial.val, repeatAt, ite_eq_left ho]

def step (d : FaceData) (p n : ℕ) (acc : ℤ) (r : Exp) : ℤ :=
  let (i,j,k) := r
  if i < d.a || j < d.b || k < d.c then acc else
  let x := i-d.a
  let y := j-d.b
  let z := k-d.c
  let g := d.group x y z
  if g != n then acc else
  let v := coeff p (21*i+22*j+26*k)
  let u := if d.odd x y z then -(v.natAbs : ℤ) else v
  if x+y+z == (if g == 0 then 0 else 1) || u < 0 then acc + u else acc

def summand (d : FaceData) (p n : ℕ) (r : Exp) :=
  d.contribution r.1 r.2.1 r.2.2 (coeff p (slot r)) n

theorem step_eq (d : FaceData) (p n : ℕ) (acc : ℤ) (r : Exp) :
    d.step p n acc r = acc + d.summand p n r := by
  obtain ⟨i,j,k⟩ := r
  simp only [step, summand, contribution, signed, slot]
  split_ifs <;> simp

def score (d : FaceData) (p n : ℕ) := margin p d.X d.Y d.Z d.a d.b d.c d.mask n

theorem score_eq (d : FaceData) (p n : ℕ) :
    (d.score p n:ℝ) = ∑ r ∈ terms, (d.summand p n r:ℝ) := by
  have h (l : List Exp) (a : ℤ) :
      l.foldl (d.step p n) a = a + (l.map (d.summand p n)).sum := by
    induction l generalizing a with
    | nil => simp
    | cons r l ih => simp only [List.foldl_cons, ih, step_eq, List.map_cons, List.sum_cons, add_assoc]
  change (↑(monomials.foldl (d.step p n) 0):ℝ) = _
  rw [h, zero_add, ← List.sum_toFinset _ distinct, Int.cast_sum]
  rfl

theorem groups_sum (d : FaceData) (p : Pt) (f : ℕ → Exp → ℝ) :
    d.groups p (fun n => ∑ r ∈ terms, f n r) =
    ∑ r ∈ terms, d.groups p (fun n => f n r) := by
  unfold groups
  split_ifs <;> simp [sum_add_distrib, mul_sum]

def polyVal (d : FaceData) (p : Pt) (w : ℕ) (t : ℝ) :=
  ∑ r ∈ terms, (coeff w (slot r):ℝ) * d.term p r.1 r.2.1 r.2.2 t

theorem poly_lower {d : FaceData} {p : Pt} (hd : d.Valid) (hp : Inward d.X d.Y d.Z p)
    (w : ℕ) :
    mon d.a d.b d.c p * d.groups p (fun n => (d.score w n:ℝ)) ≤ d.polyVal p w 0 := by
  simp_rw [score_eq]
  rw [groups_sum d p (fun n r => (d.summand w n r:ℝ)), mul_sum]
  exact sum_le_sum fun r _ => per_term hd hp _ _ _ _

theorem poly_eval {d : FaceData} {p : Pt} {t : ℝ} {s : T} {a : Word}
    (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : Encodes s a) :
    (d.test p hp t ht ht').L (decodePoly a) = d.polyVal p s.p t := by
  rw [decode_terms ha, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, test_mon hd hp ht ht']

theorem poly_continuous (d : FaceData) (p : Pt) (w : ℕ) :
    Continuous (d.polyVal p w) := by
  unfold polyVal
  apply continuous_finsetSum
  intro r _
  unfold term scale
  split_ifs <;> fun_prop

open Filter Topology

theorem limit_bound {d : FaceData} {p : Pt} {v : Fn} {s : T}
    (hd : d.Valid) (hp : Inward d.X d.Y d.Z p) (hv : d.Zeros v)
    (hs : Models s v) (ok : s.ok = true) :
    |(F:ℝ) * v p - d.polyVal p s.p 0| ≤ d.cost p * s.e := by
  obtain ⟨a,ha,he⟩ := hs ok
  have hl : Tendsto (d.polyVal p s.p) (𝓝[>] 0) (𝓝 (d.polyVal p s.p 0)) :=
    (d.poly_continuous p s.p).continuousWithinAt
  apply le_of_tendsto (((tendsto_const_nhds (x := (F:ℝ))).mul (sample_limit hp hv)).sub hl).abs
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with t ht ht'
  change t < 1 at ht'
  have h := he.2 _ _ (cost_nonneg hd hp) (control hd hp ht ht'.le)
  rw [map_sub, map_smul, smul_eq_mul, test_eval hp hv ht ht'.le,
    poly_eval hd hp ht ht'.le ha] at h
  exact h

end
end Enclosure.FaceData
