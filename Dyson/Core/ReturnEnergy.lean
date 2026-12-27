module
public import Dyson.Core.Harmonic

/-! Exact first-return energy identity for a nonreversible period.
There is no need to minimize over symmetric trial functions. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset

variable {α : Type} [Fintype α]

def energy (U : M α) (z : ℝ) (f : α → ℝ) : ℝ :=
  f ⬝ᵥ f - z * (f ⬝ᵥ (U *ᵥ f))

theorem energy_transpose (U : M α) (z : ℝ) (f : α → ℝ) :
    energy Uᵀ z f = energy U z f := by
  rw [energy,energy, Matrix.mulVec_transpose,Matrix.dotProduct_mulVec,dotProduct_comm f (vecMul f U)]

theorem square_nonneg (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem energy_drop (U : M α) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (f : α → ℝ) :
    z * (f ⬝ᵥ f - (U *ᵥ f) ⬝ᵥ (U *ᵥ f)) ≤ 2 * energy U z f := by
  have he := square_nonneg (f - U *ᵥ f)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (U *ᵥ f) f] at he
  unfold energy
  nlinarith [mul_nonneg hz.1 he, mul_nonneg (sub_nonneg.mpr hz.2) (square_nonneg f)]

theorem Submarkov.jensen {U : M α} (h : Submarkov U) (v : α → ℝ) (i : α) :
    (U *ᵥ v) i * (U *ᵥ v) i ≤ (U *ᵥ fun j => v j * v j) i := by
  let c := (U *ᵥ v) i
  have he (j : α) : 2*c*(U i j * v j) ≤ U i j * (v j * v j) + U i j * (c*c) := by
    nlinarith [mul_nonneg (h.nonneg i j) (sq_nonneg (v j - c))]
  have hb := sum_le_sum (s := univ) (fun j _ => he j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul] at hb
  change 2*c*c ≤ (U *ᵥ fun j => v j * v j) i + (∑ j, U i j) * (c*c) at hb
  change c*c ≤ _
  linarith [mul_le_of_le_one_left (mul_self_nonneg c) (h.total i)]

theorem Submarkov.l2 {U : M α} (h : Submarkov U) (ht : Submarkov Uᵀ) (v : α → ℝ) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ v) ≤ v ⬝ᵥ v :=
  (sum_le_sum (s := univ) (fun i _ => h.jensen v i)).trans
    (Submarkov.sum ht (v := fun i => v i * v i) (fun i => mul_self_nonneg (v i)))

theorem Submarkov.energy_nonneg {U : M α} (h : Submarkov U) (ht : Submarkov Uᵀ)
    {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (f : α → ℝ) : 0 ≤ energy U z f := by
  linarith [energy_drop U hz f, mul_nonneg hz.1 (sub_nonneg.mpr (h.l2 ht f))]

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def returnMass (X : M (D ⊕ I)) : ℝ := ∑ i, ∑ j, passage X i j

theorem source_mass {X : M (D ⊕ I)} (h : IsUnit (1-inside X).det) :
    source D I ⬝ᵥ (X *ᵥ potential X) = returnMass X := by
  rw [harmonic h]
  simp [source, dotProduct,Fintype.sum_sum_type,returnMass,Matrix.mulVec]

theorem harmonic_excess {X : M (D ⊕ I)} (h : IsUnit (1-inside X).det) :
    excess X ⬝ᵥ (X *ᵥ potential X) = excess X ⬝ᵥ excess X := by
  rw [harmonic h]
  simp [excess,dotProduct,Fintype.sum_sum_type]

/-- Exact first-return energy identity. Both mixed terms use the same
potential and can be estimated in the two time directions. -/
theorem return_energy {U : M (D ⊕ I)} {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1)
    (h : Submarkov U) :
    let χ := source D I
    let f := excess (z • U)
    returnMass (z • U) = z*(χ ⬝ᵥ (U *ᵥ χ)) +
      z*(f ⬝ᵥ (U *ᵥ χ)) + z*(f ⬝ᵥ (Uᵀ *ᵥ χ)) - energy U z f := by
  have ha := source_mass (int_unit hz h)
  have hb := harmonic_excess (int_unit hz h)
  rw [potential_split, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_add, dotProduct_add, Matrix.dotProduct_mulVec (source D I) U (excess _),
    ← Matrix.mulVec_transpose, dotProduct_comm (Uᵀ *ᵥ _)] at ha
  rw [potential_split, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_add, dotProduct_add] at hb
  dsimp only
  unfold energy
  linarith

end Dyson.Core.Network
