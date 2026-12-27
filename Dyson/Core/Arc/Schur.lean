module
public import Dyson.Core.Arc.Experiment

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def disc (z : ℝ) (X : Aug α) := 1 - z • kernel X
def potential (z : ℝ) (X : Aug α) := (disc z X)⁻¹ *ᵥ drift X
def gain (z : ℝ) (X : Aug α) := 2 * (work X + z * (rear X ⬝ᵥ potential z X))
def pencil (z : ℝ) (α : Type) [DecidableEq α] : Aug α :=
  fromBlocks ((-z) • 1) 0 0 1
def score (z : ℝ) (X : Aug α) := 2 * (unit α + pencil z α * X).det

theorem pencil_blocks (z : ℝ) (X : Aug α) :
    unit α + pencil z α * X = fromBlocks (disc z X) ((-z) • replicateCol Unit (drift X))
      (replicateRow Unit (rear X)) (Matrix.of fun _ _ => work X) := by
  have he : X = fromBlocks (kernel X) (replicateCol Unit (drift X))
      (replicateRow Unit (rear X)) (Matrix.of fun _ _ => work X) := by
    ext i j; cases i <;> cases j <;> rfl
  conv_lhs => rw [he]
  rw [unit,pencil,fromBlocks_multiply]
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add,fromBlocks_add]
  simp only [disc,neg_smul,sub_eq_add_neg]

theorem score_eq (hz : z ∈ Set.Ico (0:ℝ) 1) {X : Aug α} (hx : Submarkov (kernel X)) :
    score z X = (disc z X).det * gain z X := by
  have hd : IsUnit (disc z X).det := hx.det (by rw [abs_of_nonneg hz.1]; exact hz.2)
  let inst := Matrix.invertibleOfIsUnitDet _ hd
  rw [score,pencil_blocks,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (n := Unit),
    Matrix.mul_smul,Matrix.mul_assoc]
  simp only [gain,potential,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,replicateRow_apply,replicateCol_apply,mulVec,dotProduct]
  ring

theorem score_test (z c : ℝ) : Test (α := α) (fun X => c * score z X) := by
  refine ⟨Ext α,inferInstance,inferInstance,c*2,unit α,pencil z α,1,fun X => ?_⟩
  simp only [score,mul_one,mul_assoc]

theorem disc_det (z : ℝ) (B : Finset α) (A : M α) {X : Aug α}
    (hx : kernel X = blind B * A) : (disc z X).det = (op B z A).det := by
  rw [disc,op,remain,hx,← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]

theorem cut_sub {A : M α} (ha : Submarkov A) (B : Finset α) :
    Submarkov (blind B * A) := (arrow_routing _).submarkov.mul ha

end Dyson.Core.Arc
