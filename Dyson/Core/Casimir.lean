module
public import Dyson.Core.Angular

/-! The total spin squared and its commutation relations. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Angular
open Matrix Quantum

variable {α : Type} [Fintype α] [DecidableEq α]

def X (α : Type) [Fintype α] [DecidableEq α] := copies α sx
def Y (α : Type) [Fintype α] [DecidableEq α] := copies α sy
def C (α : Type) [Fintype α] [DecidableEq α] :=
  D α * U α + Mz α * Mz α + Mz α

theorem C_hermitian : (C α).IsHermitian := by
  change star _ = _
  simp only [C, star_add, star_mul, U_star, D_star, Z_star]

theorem raise_xy : raise = sx + Complex.I • sy := by
  ext i j
  cases i <;> cases j <;> simp [raise, sx, sy, pauliX, pauliY] <;>
    ring_nf <;> simp [Complex.I_sq]
  norm_num

theorem lower_xy : lower = sx + (-Complex.I) • sy := by
  ext i j
  cases i <;> cases j <;> simp [lower, sx, sy, pauliX, pauliY] <;>
    ring_nf <;> simp [Complex.I_sq]
  norm_num

theorem copies_smul (α : Type) [Fintype α] [DecidableEq α] (z : ℂ) (A : Two) :
    copies α (z • A) = z • copies α A := by
  simp only [copies, map_smul, Finset.smul_sum]

theorem U_xy : U α = X α + Complex.I • Y α := by
  rw [U, X, Y, raise_xy, copies_add, copies_smul]

theorem D_xy : D α = X α - Complex.I • Y α := by
  rw [D, X, Y, lower_xy, copies_add, copies_smul, neg_smul, sub_eq_add_neg]

theorem ud_plus : U α * D α + D α * U α = (X α * X α + Y α * Y α) +
    (X α * X α + Y α * Y α) := by
  rw [U_xy, D_xy]
  simp only [mul_add, add_mul, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem C_eq : C α = X α ^ 2 + Y α ^ 2 + Mz α ^ 2 := by
  have he : C α + C α = (X α ^ 2 + Y α ^ 2 + Mz α ^ 2) +
      (X α ^ 2 + Y α ^ 2 + Mz α ^ 2) := by
    rw [C, sq, sq, sq, add_add_add_comm (D α * U α + _) _ _ _, ← ud]
    have h := ud_plus (α := α)
    calc
      _ = (U α * D α + D α * U α) + (Mz α * Mz α + Mz α * Mz α) := by abel
      _ = _ := by rw [h]; abel
  ext i j
  have h := congrArg (fun A : Op α => A i j) he
  simp only [Matrix.add_apply] at h
  simp only [Matrix.add_apply]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (by rw [two_mul,two_mul]; exact h)

theorem du_eq : D α * U α = C α - Mz α * Mz α - Mz α := by rw [C]; abel

theorem ud_eq : U α * D α = C α - Mz α * Mz α + Mz α := by
  calc
    _ = (U α * D α - D α * U α) + D α * U α := by abel
    _ = _ := by rw [ud, du_eq]; abel

theorem C_commute_U : Commute (C α) (U α) := by
  have h₁ : U α * D α = D α * U α + (Mz α + Mz α) := by rw [← ud]; abel
  have h₂ : Mz α * U α = U α * Mz α + U α := by
    rw [add_comm]; exact sub_eq_iff_eq_add.mp zu
  change _ * _ = _ * _
  unfold C
  rw [add_mul, add_mul, mul_assoc (Mz α), mul_add (U α), mul_add (U α),
    ← mul_assoc (U α) (D α), h₁, h₂, mul_add (Mz α), ← mul_assoc (Mz α), h₂]
  simp only [add_mul, h₂]
  noncomm_ring

theorem C_commute_D : Commute (C α) (D α) := by
  have h := congrArg star (C_commute_U (α := α)).eq
  have hc : star (C α) = C α := C_hermitian.isSelfAdjoint
  simp only [star_mul, U_star, hc] at h
  exact h.symm

theorem C_commute_Z : Commute (C α) (Mz α) := by
  have h := ((C_commute_U (α := α)).mul_right C_commute_D).sub_right
    (C_commute_D.mul_right C_commute_U)
  rw [ud] at h
  have he := h.eq
  rw [mul_add, add_mul] at he
  change _ * _ = _ * _
  ext i j
  have hz := congrArg (fun A : Op α => A i j) he
  simp only [Matrix.add_apply] at hz
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (by rw [two_mul,two_mul]; exact hz)

theorem commute_C_of_all {A : Op α} (hu : Commute A (U α)) (hd : Commute A (D α))
    (hz : Commute A (Mz α)) : Commute A (C α) :=
  ((hd.mul_right hu).add_right (hz.mul_right hz)).add_right hz

end Dyson.Core.Angular
