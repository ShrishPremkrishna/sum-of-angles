import AngleSum.Main
import AngleSum.ManyLines.Main
import AngleSum.Bent.Main
import Mathlib.Data.Int.CardIntervalMod

/-! Where the bounds are attained, and other short remarks of the paper. The first part has the
statements, the second the proofs. At the end `#guard_msgs` checks that the proofs use only the three
standard axioms: any other list is an error.

As in the other statement files, `Space d` is ℝ^d, `arccos |⟪x, y⟫|` is the angle between two lines in
radians, and K t = arcsin |t| / (π/2). A double sum over i and j counts ordered pairs, including the
diagonal, and `pairSum` counts each pair i < j once. `repeated hd e N` is the basis e repeated in turn,
e 0, ..., e (d-1), e 0, e 1, ..., up to N vectors. -/

noncomputable section
namespace FejesToth.Attained
open Real MeasureTheory FejesToth.Angles FejesToth.ManyLines
open scoped RealInnerProductSpace

/-! ## Statements -/

/-- When d divides N, the evenly repeated orthonormal basis attains equality in `Angles.AngleBound`
and `Sharp.AngleBound`. It is a tight frame of unit vectors. -/
def RepeatedAngles : Prop :=
  ∀ {d N : ℕ} (hd : 0 < d), d ∣ N → ∀ e : OrthonormalBasis (Fin d) ℝ (Space d),
    (∀ i, ‖repeated hd e N i‖ = 1) ∧ Tight (repeated hd e N) ∧
      ∑ i, ∑ j, arccos |⟪repeated hd e N i, repeated hd e N j⟫| =
        π / 2 * ((N : ℝ) ^ 2 - (N : ℝ) ^ 2 / d)

/-- For d ≤ 75 and d dividing N, the largest sum of angles over all N unit vectors. -/
def LargestSum : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ≤ 75 → d ∣ N →
    IsGreatest {s : ℝ | ∃ x : Fin N → Space d, (∀ i, ‖x i‖ = 1) ∧
      s = ∑ i, ∑ j, arccos |⟪x i, x j⟫|} (π / 2 * ((N : ℝ) ^ 2 - (N : ℝ) ^ 2 / d))

/-- For every d and d dividing N, the largest sum of angles over all unit-norm tight frames. -/
def LargestTightSum : Prop :=
  ∀ {d N : ℕ}, 0 < d → d ∣ N →
    IsGreatest {s : ℝ | ∃ x : Fin N → Space d, (∀ i, ‖x i‖ = 1) ∧ Tight x ∧
      s = ∑ i, ∑ j, arccos |⟪x i, x j⟫|} (π / 2 * ((N : ℝ) ^ 2 - (N : ℝ) ^ 2 / d))

/-- The uniform measure on an orthonormal basis: mass 1/d at each basis vector. -/
def basisMeasure {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ (Space d)) : Measure (Sphere d) :=
  ∑ k, (d : ENNReal)⁻¹ • Measure.dirac ⟨e k, by simp⟩

/-- It is an isotropic probability measure, and its mean angle is (π/2)(1 - 1/d). -/
def BasisAngle : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ e : OrthonormalBasis (Fin d) ℝ (Space d),
    IsProbabilityMeasure (basisMeasure e) ∧ Isotropic (basisMeasure e) ∧
      (∫ x, ∫ y, arccos |⟪(x : Space d), (y : Space d)⟫| ∂(basisMeasure e) ∂(basisMeasure e)) =
        π / 2 * (1 - 1 / (d : ℝ))

/-- For d ≤ 75, the largest mean angle over all Borel probability measures on the sphere. -/
def LargestMean : Prop :=
  ∀ {d : ℕ}, 0 < d → d ≤ 75 →
    IsGreatest {s : ℝ | ∃ μ : Measure (Sphere d), IsProbabilityMeasure μ ∧
      s = ∫ x, ∫ y, arccos |⟪(x : Space d), (y : Space d)⟫| ∂μ ∂μ} (π / 2 * (1 - 1 / (d : ℝ)))

/-- For every d, the largest mean angle over all isotropic probability measures. -/
def LargestIsotropicMean : Prop :=
  ∀ {d : ℕ}, 0 < d →
    IsGreatest {s : ℝ | ∃ μ : Measure (Sphere d), IsProbabilityMeasure μ ∧ Isotropic μ ∧
      s = ∫ x, ∫ y, arccos |⟪(x : Space d), (y : Space d)⟫| ∂μ ∂μ} (π / 2 * (1 - 1 / (d : ℝ)))

/-- When d does not divide N, the repeated basis stays below the bound. -/
def RepeatedBelow : Prop :=
  ∀ {d N : ℕ} (hd : 0 < d), ¬ d ∣ N → ∀ e : OrthonormalBasis (Fin d) ℝ (Space d),
    ∑ i, ∑ j, arccos |⟪repeated hd e N i, repeated hd e N j⟫| <
      π / 2 * ((N : ℝ) ^ 2 - (N : ℝ) ^ 2 / d)

/-- For N > 2d the number N - d of `ManyLines.EnergyBound` is less than the sum of K for the repeated
basis. -/
def EnergyBelow : Prop :=
  ∀ {d N : ℕ} (hd : 0 < d), 2 * d < N → ∀ e : OrthonormalBasis (Fin d) ℝ (Space d),
    (N : ℝ) - d < pairSum K (repeated hd e N)

/-- The bound of Glazyrin and Park for the cosines of the angles, from `ManyLines.EnergyBound`. -/
def CosineBound : Prop :=
  ∀ {d N : ℕ} (x : Fin N → Space d), (∀ i, ‖x i‖ = 1) →
    (N : ℝ) - d ≤ pairSum (fun t => cos (arccos |t|)) x

/-- K is larger than the squared inner product for angles between π/4 and π/2, and smaller for angles
between 0 and π/4. -/
def Compare : Prop :=
  ∀ {d : ℕ} (x y : Space d), ‖x‖ = 1 → ‖y‖ = 1 →
    (π / 4 < arccos |⟪x, y⟫| → arccos |⟪x, y⟫| < π / 2 → ⟪x, y⟫ ^ 2 < K ⟪x, y⟫) ∧
      (0 < arccos |⟪x, y⟫| → arccos |⟪x, y⟫| < π / 4 → K ⟪x, y⟫ < ⟪x, y⟫ ^ 2)

/-- `Angles.MeasureUniversalBound` in radians. -/
def MeasureUniversalAngleBound : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ μ : Measure (Sphere d), IsProbabilityMeasure μ →
    (∫ x, ∫ y, arccos |⟪(x : Space d), (y : Space d)⟫| ∂μ ∂μ) ≤ π / 2 * (1 - 0.9476 / (d : ℝ))

/-! ## Proofs -/

private theorem arccos_K (a : ℝ) : arccos |a| = π / 2 - π / 2 * K a := by
  rw [← K_eq]; rfl

section Repeated
variable {d N : ℕ}

/-- The place of the i-th vector in the basis. -/
private def place (hd : 0 < d) (i : Fin N) : Fin d := ⟨i % d, Nat.mod_lt _ hd⟩

private theorem K_repeated (hd : 0 < d) (e : OrthonormalBasis (Fin d) ℝ (Space d)) (i j : Fin N) :
    K ⟪repeated hd e N i, repeated hd e N j⟫ = if place hd i = place hd j then 1 else 0 := by
  change K ⟪e (place hd i), e (place hd j)⟫ = _
  rw [orthonormal_iff_ite.mp e.orthonormal]
  split_ifs
  · rw [K, abs_one, arcsin_one]
    exact div_self h_pos.ne'
  · simp [K]

/-- How often the k-th basis vector occurs. -/
private def count (N : ℕ) (hd : 0 < d) (k : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin N => place hd i = k).card

private theorem sum_place (hd : 0 < d) (g : Fin d → ℝ) :
    ∑ i : Fin N, g (place hd i) = ∑ k, (count N hd k : ℝ) * g k := by
  rw [← Finset.sum_fiberwise Finset.univ (place hd)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul]
  rfl

private theorem sum_count (hd : 0 < d) : ∑ k, (count N hd k : ℝ) = N := by
  simpa using (sum_place (N := N) hd fun _ => 1).symm

private theorem sum_K (hd : 0 < d) (e : OrthonormalBasis (Fin d) ℝ (Space d)) :
    ∑ i, ∑ j, K ⟪repeated hd e N i, repeated hd e N j⟫ = ∑ k, (count N hd k : ℝ) ^ 2 := by
  have (i : Fin N) : ∑ j, K ⟪repeated hd e N i, repeated hd e N j⟫ = count N hd (place hd i) := by
    simp only [K_repeated, count, Finset.sum_boole, eq_comm]
  simp only [this, sum_place hd fun k => (count N hd k : ℝ), sq]

private theorem sum_angles {x : Fin N → Space d} :
    ∑ i, ∑ j, arccos |⟪x i, x j⟫| = π / 2 * ((N : ℝ) ^ 2 - ∑ i, ∑ j, K ⟪x i, x j⟫) := by
  simp only [arccos_K, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The squares of the deviations from N/d. -/
private theorem sum_deviation (hd : 0 < d) :
    ∑ k, ((count N hd k : ℝ) - N / d) ^ 2 = ∑ k, (count N hd k : ℝ) ^ 2 - (N : ℝ) ^ 2 / d := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_count, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem count_eq (hd : 0 < d) (h : d ∣ N) (k : Fin d) : (count N hd k : ℝ) = N / d := by
  have hc : count N hd k = N / d := by
    have h1 : count N hd k = ∑ i : Fin N, if (i : ℕ) % d = k then 1 else 0 := by
      rw [count, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => by simp only [place, Fin.ext_iff]
    have h2 := Nat.count_modEq_card N hd k
    rw [Nat.mod_eq_zero_of_dvd h, ite_eq_right (Nat.not_lt_zero _), add_zero,
      Nat.count_eq_card_filter_range, Finset.card_filter] at h2
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => if i % d = (k : ℕ) then 1 else 0), ← h2]
    exact Finset.sum_congr rfl fun i _ => by simp only [Nat.ModEq, Nat.mod_eq_of_lt k.isLt]
  rw [hc, Nat.cast_div h (by exact_mod_cast hd.ne')]

theorem repeatedAngles : RepeatedAngles := by
  intro d N hd h e
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨repeated_norm hd e N, fun v => ?_, ?_⟩
  · change ∑ i : Fin N, ⟪v, e (place hd i)⟫ ^ 2 = _
    rw [sum_place hd fun k => ⟪v, e k⟫ ^ 2]
    simp only [count_eq hd h, ← Finset.mul_sum, e.sum_sq_inner_left]
  · rw [sum_angles, sum_K]
    simp only [count_eq hd h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem largestSum : LargestSum := by
  intro d N hd hu h
  obtain ⟨h1, -, h2⟩ := repeatedAngles hd h (EuclideanSpace.basisFun (Fin d) ℝ)
  refine ⟨⟨_, h1, h2.symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Bent.angleBound hd hu x hx

theorem largestTightSum : LargestTightSum := by
  intro d N hd h
  obtain ⟨h1, ht, h2⟩ := repeatedAngles hd h (EuclideanSpace.basisFun (Fin d) ℝ)
  refine ⟨⟨_, h1, ht, h2.symm⟩, ?_⟩
  rintro _ ⟨x, hx, ht, rfl⟩
  exact angleBound hd x hx ht

theorem repeatedBelow : RepeatedBelow := by
  intro d N hd h e
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sum_angles, sum_K]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) (by positivity)
  rw [← sub_pos, ← sum_deviation hd]
  refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
  refine sq_pos_of_ne_zero fun h0 => h ?_
  refine ⟨count N hd ⟨0, hd⟩, ?_⟩
  have : (N : ℝ) = d * count N hd ⟨0, hd⟩ := by
    rw [sub_eq_zero.mp h0]
    field_simp
  exact_mod_cast this

theorem energyBelow : EnergyBelow := by
  intro d N hd h e
  have h1 := two_pairSum K (repeated hd e N)
  have h2 : ∑ i, ∑ j, off (fun i j => K ⟪repeated hd e N i, repeated hd e N j⟫) i j =
      ∑ i, ∑ j, K ⟪repeated hd e N i, repeated hd e N j⟫ - N := by
    have (i j : Fin N) : off (fun i j => K ⟪repeated hd e N i, repeated hd e N j⟫) i j =
        K ⟪repeated hd e N i, repeated hd e N j⟫ - if i = j then 1 else 0 := by
      unfold off
      split_ifs with hij
      · rw [K_repeated, hij, ite_eq_left rfl, sub_self]
      · rw [sub_zero]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp
  rw [h2, sum_K] at h1
  have hs := sum_count (N := N) hd
  have h3 : 0 < ∑ k, ((count N hd k : ℝ) - 1) * ((count N hd k : ℝ) - 2) := by
    refine Finset.sum_pos' (fun k _ => ?_) ?_
    · rcases count N hd k with _ | _ | n
      · norm_num
      · norm_num
      · push_cast
        nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · by_contra hc
      have hle (k : Fin d) : (count N hd k : ℝ) ≤ 2 := by
        by_contra hk
        exact hc ⟨k, Finset.mem_univ _, by nlinarith⟩
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hle k
      rw [hs] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have h' : (2 * d : ℝ) < N := by exact_mod_cast h
      linarith
  have h4 (k : Fin d) : ((count N hd k : ℝ) - 1) * ((count N hd k : ℝ) - 2) =
      (count N hd k : ℝ) ^ 2 - 3 * count N hd k + 2 := by ring
  simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

end Repeated

/-! The measure on a basis. -/

section Basis
variable {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ (Space d))

private theorem integral_basis (f : Sphere d → ℝ) :
    ∫ x, f x ∂(basisMeasure e) = 1 / d * ∑ k, f ⟨e k, by simp⟩ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [basisMeasure]
  have h : (d : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hd.ne')
  rw [basisMeasure, integral_finsetSum_measure fun k _ => (integrable_dirac (by simp)).smul_measure h,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    smul_eq_mul]

theorem basisAngle : BasisAngle := by
  intro d hd e
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨⟨?_⟩, fun v => ?_, ?_⟩
  · simp only [basisMeasure, sum_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)
  · rw [integral_basis]
    simp only [e.sum_sq_inner_left]
    ring
  · simp only [integral_basis, orthonormal_iff_ite.mp e.orthonormal]
    have (i j : Fin d) : arccos |if i = j then (1:ℝ) else 0| =
        π / 2 - if i = j then π / 2 else 0 := by split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Basis

theorem largestMean : LargestMean := by
  intro d hd hu
  obtain ⟨h1, -, h2⟩ := basisAngle hd (EuclideanSpace.basisFun (Fin d) ℝ)
  refine ⟨⟨_, h1, h2.symm⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Bent.measureAngleBound hd hu μ hμ

theorem largestIsotropicMean : LargestIsotropicMean := by
  intro d hd
  obtain ⟨h1, hi, h2⟩ := basisAngle hd (EuclideanSpace.basisFun (Fin d) ℝ)
  refine ⟨⟨_, h1, hi, h2.symm⟩, ?_⟩
  rintro _ ⟨μ, hμ, hi, rfl⟩
  exact measureAngleBound hd μ hμ hi

theorem cosineBound : CosineBound := by
  intro d N x hx
  have hE := energyBound x hx
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hE
  refine (sub_le_iff_le_add'.mpr hE).trans ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have ht := unit_inner (hx i) (hx j)
  have h0 := abs_nonneg ⟪x i, x j⟫
  change _ ≤ cos (arccos |⟪x i, x j⟫|)
  rw [cos_arccos (by linarith) ht]
  have := mul_le_sin (arcsin_nonneg.mpr h0) (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) ht] at this
  refine le_trans (le_of_eq ?_) this
  unfold K FejesToth.h
  field_simp

theorem compare : Compare := by
  intro d x y hx hy
  have ht := unit_inner hx hy
  have h0 := abs_nonneg ⟪x, y⟫
  have hK : K ⟪x, y⟫ = 1 - 2 / π * arccos |⟪x, y⟫| := by
    rw [arccos_K]
    field_simp
    ring
  have hq : ⟪x, y⟫ ^ 2 = 1 / 2 + cos (2 * arccos |⟪x, y⟫|) / 2 := by
    rw [cos_two_mul, cos_arccos (by linarith) ht, sq_abs]
    ring
  rw [hK, hq]
  generalize arccos |⟪x, y⟫| = θ
  have hp : 2 / π * (π / 2) = 1 := by field_simp
  constructor
  · intro h1 h2
    have := mul_lt_sin (x := 2 * θ - π / 2) (by linarith) (by linarith)
    rw [sin_sub_pi_div_two] at this
    linarith
  · intro h1 h2
    have := mul_lt_sin (x := π / 2 - 2 * θ) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at this
    linarith

theorem measureUniversalAngleBound : MeasureUniversalAngleBound := by
  intro d hd μ hμ
  let F := fun x y : Sphere d => K ⟪(x : Space d), (y : Space d)⟫
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry K; fun_prop
  have hp : Integrable (fun x => ∫ y, F x y ∂μ) μ :=
    (hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (.of_compactSpace _)).integral_prod_left
  have he (x : Sphere d) : (∫ y, arccos |⟪(x : Space d), (y : Space d)⟫| ∂μ) =
      π / 2 - π / 2 * ∫ y, F x y ∂μ := by
    have hi : Integrable (F x) μ := (show Continuous (F x) by unfold F K; fun_prop)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [arccos_K]
    unfold F at hi ⊢
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hp.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, mul_sub, mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (measureUniversalBound hd μ hμ) (by positivity)) _

/-! ## Audit -/

example : RepeatedAngles := repeatedAngles
example : LargestSum := largestSum
example : LargestTightSum := largestTightSum
example : BasisAngle := basisAngle
example : LargestMean := largestMean
example : LargestIsotropicMean := largestIsotropicMean
example : RepeatedBelow := repeatedBelow
example : EnergyBelow := energyBelow
example : CosineBound := cosineBound
example : Compare := compare
example : MeasureUniversalAngleBound := measureUniversalAngleBound

/-- info: 'FejesToth.Attained.repeatedAngles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repeatedAngles
/-- info: 'FejesToth.Attained.largestSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms largestSum
/-- info: 'FejesToth.Attained.largestTightSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms largestTightSum
/-- info: 'FejesToth.Attained.basisAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms basisAngle
/-- info: 'FejesToth.Attained.largestMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms largestMean
/-- info: 'FejesToth.Attained.largestIsotropicMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms largestIsotropicMean
/-- info: 'FejesToth.Attained.repeatedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repeatedBelow
/-- info: 'FejesToth.Attained.energyBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energyBelow
/-- info: 'FejesToth.Attained.cosineBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cosineBound
/-- info: 'FejesToth.Attained.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare
/-- info: 'FejesToth.Attained.measureUniversalAngleBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms measureUniversalAngleBound

end FejesToth.Attained
