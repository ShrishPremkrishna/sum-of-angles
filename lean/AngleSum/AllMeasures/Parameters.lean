import AngleSum.AllMeasures.Scalar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! All 22 parameter checks take place over the rationals. The coefficient
8.55 is a slightly rounded-down bound for 16 / (π² - 8). -/
noncomputable section
namespace FejesToth.AllMeasures

structure Valid (n s F G A H L : ℝ) : Prop where
  hs : s ∈ Set.Icc (0:ℝ) 1
  hf : F = mix s low.f high.f
  hg : G = mix s low.g high.g
  ha : A = mix s low.A high.A
  heta : A = F^2/4 - F*G - G^2/4 - H
  hl : L = (3*F+G)/2-11/20
  he : (n-1)*G = 2*F
  pos : 0 < G
  le : G ≤ 1
  fpos : 0 ≤ F
  residual : 0 ≤ n*H - (1-G)*L^2/G
  bracket : 0 ≤ (1+F)*8.55 - (2*F*(1+F) + F*(F+G)/2 + (n-1)*H)

private def test (k : ℕ) : Prop :=
  let n : ℚ := k+2
  let s := 55*(n-2)/(143+46*(n-1))
  let F := (1-s)*(1/4)+s*(9/10)
  let G := (1-s)*(1/2)+s*(9/110)
  let A := (1-s)*((1/4)^2/4-(1/4)*(1/2)-(1/2)^2/4-7/50) +
    s*((9/10)^2/4-(9/10)*(9/110)-(9/110)^2/4-14/25)
  let H := F^2/4 - F*G - G^2/4 - A
  let L := (3*F+G)/2-11/20
  0 ≤ s ∧ s ≤ 1 ∧ (n-1)*G = 2*F ∧ 0 < G ∧ G ≤ 1 ∧ 0 ≤ F ∧
  0 ≤ n*H - (1-G)*L^2/G ∧
  0 ≤ (1+F)*(171/20) - (2*F*(1+F) + F*(F+G)/2 + (n-1)*H)

private instance (k : ℕ) : Decidable (test k) := by unfold test; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checks : ∀ k : Fin 22, test k.val := by decide +kernel

theorem parameters {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 23) :
    ∃ s F G A H L, Valid n s F G A H L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  let N : ℚ := k+2
  let s := 55*(N-2)/(143+46*(N-1))
  let F := (1-s)*(1/4)+s*(9/10)
  let G := (1-s)*(1/2)+s*(9/110)
  let A := (1-s)*((1/4)^2/4-(1/4)*(1/2)-(1/2)^2/4-7/50) +
    s*((9/10)^2/4-(9/10)*(9/110)-(9/110)^2/4-14/25)
  let H := F^2/4 - F*G - G^2/4 - A
  let L := (3*F+G)/2-11/20
  have ht : 0 ≤ s ∧ s ≤ 1 ∧ (N-1)*G = 2*F ∧ 0 < G ∧ G ≤ 1 ∧ 0 ≤ F ∧
      0 ≤ N*H - (1-G)*L^2/G ∧
      0 ≤ (1+F)*(171/20) - (2*F*(1+F) + F*(F+G)/2 + (N-1)*H) :=
    checks ⟨k,by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := ht
  rw [show ((k+2 : ℕ):ℝ) = (N:ℝ) by simp [N]]
  refine ⟨s,F,G,A,H,L,⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · unfold F mix low high; push_cast; rfl
  · unfold G mix low high; push_cast; rfl
  · unfold A mix Endpt.A low high; push_cast; rfl
  · unfold H; push_cast; ring
  · unfold L; push_cast; rfl
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₅
  · exact_mod_cast h₆
  · exact_mod_cast h₇
  · rw [show (8.55:ℝ) = 171/20 by norm_num]
    have ht := (Rat.cast_le (K := ℝ)).mpr h₈
    push_cast at ht
    exact ht

end FejesToth.AllMeasures
