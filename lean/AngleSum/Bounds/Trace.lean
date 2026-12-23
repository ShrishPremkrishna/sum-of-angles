import AngleSum.Statements
import AngleSum.Bounds.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The weighted trace bound by adjoining an orthonormal basis with
negative weights and testing the Schur square of the enlarged Gram matrix. -/

namespace FejesToth.Angles
open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

theorem basis_sq (e : OrthonormalBasis ι ℝ E) {x : E} (hx : ‖x‖ = 1) :
    ∑ i, ⟪x,e i⟫ ^ 2 = 1 := by
  calc
    _ = ∑ i, ⟪x,e i⟫ * ⟪e i,x⟫ := Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm x (e i), sq]
    _ = 1 := by rw [e.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hx, one_pow]

theorem trace_bound [FiniteDimensional ℝ E] (hd : 0 < finrank ℝ E)
    (x : ι → E) (hx : ∀ i, ‖x i‖ = 1) (m : ι → ℝ) :
    (∑ i, m i)^2 / finrank ℝ E ≤ ∑ i, ∑ j, m i * m j * ⟪x i,x j⟫^2 := by
  let e := stdOrthonormalBasis ℝ E
  let a : ℝ := -(∑ i, m i) / finrank ℝ E
  let z := Sum.elim x (fun k => e k)
  let w := Sum.elim m (fun _ : Fin (finrank ℝ E) => a)
  have hg := Matrix.posSemidef_gram ℝ z
  have hp : PSD (fun i j => ⟪z i,z j⟫ ^ 2) := by
    simp only [sq]
    exact hg.hadamard hg
  have h := (psd_iff.mp hp).2 w
  simp only [Fintype.sum_sum_type, w, z, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib] at h
  have hcross : (∑ k, ∑ i, a * m i * ⟪e k,x i⟫^2) =
      ∑ i, ∑ k, m i * a * ⟪x i,e k⟫^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm, mul_comm a]
  rw [hcross] at h
  simp only [← Finset.mul_sum, basis_sq e (hx _), basis_sq e (e.norm_eq_one _),
    mul_one, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hpos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  unfold a at h
  field_simp at h ⊢
  linarith

end FejesToth.Angles
