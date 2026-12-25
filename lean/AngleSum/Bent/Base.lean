import AngleSum.Bent.Positive

/-! Two positive kernels: S0 and B0 stay positive after a quadratic form in q, s, V and in D, G, U is
taken away. The two rational matrices lie just below the inverse Gram matrices of these functions. -/
noncomputable section
namespace FejesToth.Bent
open FejesToth.Angles Real Set Sharp

/-- A quadratic form in three numbers, by leading minors. -/
theorem quad3 {A B C E G F : ℝ} (hA : 0 < A) (hD : 0 < A*C-B^2)
    (h : 0 ≤ A*C*F+2*B*E*G-A*G^2-C*E^2-F*B^2) (x y z : ℝ) :
    0 ≤ A*x^2+2*B*(x*y)+2*E*(x*z)+C*y^2+2*G*(y*z)+F*z^2 := by
  have e : (A*(A*C-B^2))*(A*x^2+2*B*(x*y)+2*E*(x*z)+C*y^2+2*G*(y*z)+F*z^2) =
      (A*C-B^2)*(A*x+B*y+E*z)^2+((A*C-B^2)*y+(A*G-B*E)*z)^2+
        A*(A*C*F+2*B*E*G-A*G^2-C*E^2-F*B^2)*z^2 := by ring
  exact nonneg_of_mul_nonneg_right (e ▸ by positivity) (mul_pos hA hD)

/-! The rational matrices, upper triangles by rows. -/

def T : Fin 6 → ℝ := ![933863778/10^6, -227351482/10^6, -416017839/10^6, 55912754/10^6, 96440739/10^6,
  333410925/10^6]
def P : Fin 6 → ℝ := ![50301488/10^6, 2235274/10^6, -101414870/10^6, 140735/10^6, -4188799/10^6,
  319665081/10^6]

set_option maxHeartbeats 1000000 in
theorem sym_base : On (fun b c => S0 b c - form Sharp.q s V (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) b c) := by
  let M : Fin 3 → Fin 3 → ℝ := ![![-T 0, -T 1, -T 2], ![-T 1, -T 3, -T 4], ![-T 2, -T 4, -T 5]]
  have cond (v : Fin 3 → ℝ) : ∃ a : Fin 3 → ℝ, 0 ≤ 1*(2*∑ k, a k*v (id k)-∑ k, ∑ l, a k*a l*sym k l)+
      ∑ k, ∑ l, v k*v l*M k l := by
    refine ⟨![T 0*v 0+T 1*v 1+T 2*v 2, T 1*v 0+T 3*v 1+T 4*v 2, T 2*v 0+T 4*v 1+T 5*v 2], ?_⟩
    have h := near_form (N := sym) (N' := symN) (ε := 1/10^9) (by norm_num) (fun _ => 1)
      (by simpa using sym_near)
      ![T 0*v 0+T 1*v 1+T 2*v 2, T 1*v 0+T 3*v 1+T 4*v 2, T 2*v 0+T 4*v 1+T 5*v 2]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) zero_le_one) _)
    simp only [M, symN, T, Fin.sum_univ_three, id, Matrix.cons_val, Fintype.card_fin]
    generalize v 0 = x
    generalize v 1 = y
    generalize v 2 = z
    refine (quad3 (A := 137933226271608265347/100000000000000000000000) (B := -170453254505188784899/500000000000000000000000)
      (E := -216337855327318129521/500000000000000000000000) (C := 130749440608859423669/1500000000000000000000000)
      (G := 42973282590949498109/500000000000000000000000) (F := 393351524729438993247/500000000000000000000000)
      (by norm_num) (by norm_num) (by norm_num) x y z).trans_eq ?_
    norm_num
    ring
  intro ι _ b hb
  have h := Dominates.positive (κ := Fin 3) (κ' := Fin 3) sym_dominates (fun b c => by
      unfold S0; rw [abs_sub_comm b c, sub_right_comm 1 b c]) ![Sharp.q,s,V] id (fun _ => rfl) M
    (by intro k l; fin_cases k <;> fin_cases l <;> rfl) zero_le_one cond b hb
  convert h using 3
  simp [M, Fin.sum_univ_three, form]
  ring

set_option maxHeartbeats 1000000 in
theorem ant_base : On (fun b c => B0 b c - form D G U (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) b c) := by
  let M : Fin 4 → Fin 4 → ℝ := ![![-2, 0, 0, 0], ![0, -P 0, -P 1, -P 2], ![0, -P 1, -P 3, -P 4],
    ![0, -P 2, -P 4, -P 5]]
  have cond (v : Fin 4 → ℝ) : ∃ a : Fin 4 → ℝ, 0 ≤ 1*(2*∑ k, a k*v (id k)-∑ k, ∑ l, a k*a l*ant k l)+
      ∑ k, ∑ l, v k*v l*M k l := by
    refine ⟨![2*v 0, P 0*v 1+P 1*v 2+P 2*v 3, P 1*v 1+P 3*v 2+P 4*v 3, P 2*v 1+P 4*v 2+P 5*v 3], ?_⟩
    have h := near_form (N := ant) (N' := antN) (ε := 1/10^9) (by norm_num) ones ant_near
      ![2*v 0, P 0*v 1+P 1*v 2+P 2*v 3, P 1*v 1+P 3*v 2+P 4*v 3, P 2*v 1+P 4*v 2+P 5*v 3]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) zero_le_one) _)
    simp only [M, antN, ones, P, Fin.sum_univ_four, id, Matrix.cons_val, Fintype.card_fin]
    generalize v 0 = t
    generalize v 1 = x
    generalize v 2 = y
    generalize v 3 = z
    refine (quad3 (A := 25012970204526599923/125000000000000000000000) (B := 1182719514596353757/125000000000000000000000)
      (E := -44657113157385514671/125000000000000000000000) (C := 430391876543613787/500000000000000000000000)
      (G := -7399987365272084151/500000000000000000000000) (F := 574194080220760647009/500000000000000000000000)
      (by norm_num) (by norm_num) (by norm_num) x y z).trans_eq ?_
    norm_num
    ring
  intro ι _ b hb
  have h := Dominates.positive (κ := Fin 4) (κ' := Fin 4) ant_dominates (fun b c => by
      unfold B1; rw [abs_sub_comm b c, sub_right_comm 1 b c]) ![fun b => b-1/2,D,G,U] id
    (fun _ => rfl) M (by intro k l; fin_cases k <;> fin_cases l <;> rfl) zero_le_one cond b hb
  convert h using 3
  simp [M, Fin.sum_univ_four, B0, form]
  ring

end FejesToth.Bent
