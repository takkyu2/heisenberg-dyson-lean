module
public import Dyson.Core.Arc.Energy

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Pass
variable {X : Aug α}

def variation (X : Aug α) (f : α → ℝ) :=
  ∑ i, ∑ j, kernel X i j * (f j-f i)^2

theorem drop_bound (hx : Submarkov (kernel X)) (hy : Submarkov (kernel X)ᵀ)
    (f : α → ℝ) : variation X f ≤ cost X 0 f f := by
  have hu (A : M α) (ha : Submarkov A) :
      ∑ i, ∑ j, A i j * f i ^ 2 ≤ norm2 f := by
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul,← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (ha.total _)
  have hv : ∑ i, ∑ j, kernel X i j * f j ^ 2 ≤ norm2 f := by
    rw [sum_comm]; exact hu _ hy
  have he : variation X f = (∑ i, ∑ j, kernel X i j * f i ^ 2) +
      (∑ i, ∑ j, kernel X i j * f j ^ 2) - 2*(f ⬝ᵥ (kernel X *ᵥ f)) := by
    simp only [variation,mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,cost]
  linarith [hu _ hx]

theorem gain_cost (hz : z ∈ Set.Ico (0:ℝ) 1) (hx : Submarkov (kernel X)) :
    gain z X = cost X 1 (potential z X) (z • potential z X) +
      (1-z^2)*norm2 (potential z X) := by
  rw [gain,cost,← bellman hz hx,norm2,norm2,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_dotProduct,dotProduct_smul,mulVec_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem Sound.bound (hX : Sound X) (hz : z ∈ Set.Ico (0:ℝ) 1) (hx : Submarkov (kernel X)) :
    (1-z)*norm2 (potential z X) ≤ gain z X := by
  rw [gain_cost hz hx]
  have he : 0 ≤ z*(1-z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2.le)
  linarith [hX 1 (potential z X) (z • potential z X),
    mul_nonneg he (norm2_pos (potential z X))]

theorem Sound.variation (hX : Sound X) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hx : Submarkov (kernel X)) (hy : Submarkov (kernel X)ᵀ) :
    Arc.variation X (potential z X) ≤ 4*gain z X + 8*work X := by
  let f := potential z X
  apply (drop_bound hx hy _).trans
  have he := hX 2 f (z • f)
  have ht := hX 0 f ((2*z-1) • f)
  rw [gain_cost hz hx]
  change cost X 0 f f ≤ 4*(cost X 1 f (z • f)+(1-z^2)*norm2 f)+8*work X
  simp only [cost,norm2,smul_dotProduct,dotProduct_smul,mulVec_smul,smul_eq_mul] at he ht ⊢
  have ha : 0 ≤ (4*(1-z^2)-2*(1-z)^2) * (f ⬝ᵥ f) :=
    mul_nonneg (by nlinarith [hz.1,hz.2]) (norm2_pos f)
  linarith

end Dyson.Core.Arc
