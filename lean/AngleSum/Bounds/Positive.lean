import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Real positive semidefinite kernels on a finite sample. -/

namespace FejesToth.Angles
open Matrix
variable {ι : Type*}

def PSD (A : ι → ι → ℝ) : Prop := (Matrix.of A).PosSemidef

theorem psd_iff [Fintype ι] {A : ι → ι → ℝ} :
    PSD A ↔ (∀ i j, A i j = A j i) ∧
      ∀ m : ι → ℝ, 0 ≤ ∑ i, ∑ j, m i * m j * A i j := by
  rw [PSD, posSemidef_iff_dotProduct_mulVec]
  have h (m : ι → ℝ) :
      star m ⬝ᵥ (Matrix.of A *ᵥ m) = ∑ i, ∑ j, m i * m j * A i j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]
  simp_rw [h]
  exact and_congr_left' (by simp [IsHermitian, eq_comm, funext_iff, Function.swap])

end FejesToth.Angles
