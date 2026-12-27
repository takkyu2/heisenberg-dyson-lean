module
public import Dyson.Core.Arc.Schur

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

theorem disc_inv (hz : z ∈ Set.Ico (0:ℝ) 1) {X : Aug α} (hx : Submarkov (kernel X)) :
    IsUnit (disc z X).det := hx.det (by rw [abs_of_nonneg hz.1]; exact hz.2)

theorem bellman (hz : z ∈ Set.Ico (0:ℝ) 1) {X : Aug α} (hx : Submarkov (kernel X)) :
    potential z X - z • (kernel X *ᵥ potential z X) = drift X := by
  rw [← smul_mulVec,← one_mulVec (potential z X),one_mulVec,← show
    disc z X *ᵥ potential z X = potential z X - (z • kernel X) *ᵥ potential z X by
      rw [disc,sub_mulVec,one_mulVec],potential,mulVec_mulVec,mul_nonsing_inv _ (disc_inv hz hx),
        one_mulVec]

theorem push (hz : z ∈ Set.Ico (0:ℝ) 1) {X : Aug α} {A : M α} (ha : Submarkov A)
    (hx : kernel X = blind B * A) : (disc z X)⁻¹ * blind B = res B z A := by
  have h := disc_inv hz (X := X) (hx.symm ▸ cut_sub ha B)
  have he : disc z X * blind B = blind B * op B z A := by
    rw [disc,hx,op,remain,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc]
  calc
    _ = ((disc z X)⁻¹ * (disc z X * blind B)) * (op B z A)⁻¹ := by
      rw [he,Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ (op_det hz ha B),mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,nonsing_inv_mul _ h,one_mul,res]

theorem raw_sub (a : Lift α) (B : Finset α) : Submarkov (kernel (raw a B)) := by
  rw [raw_kernel,← arrow_move]
  exact cut_sub (arrow_routing _).submarkov B

theorem raw_potential (a : Lift α) (B : Finset α) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    potential z (raw a B) = res B z (route a.perm) *ᵥ d a := by
  have hr : Submarkov (route a.perm) := by rw [← arrow_move]; exact (arrow_routing _).submarkov
  have he : drift (raw a B) = blind B *ᵥ d a := by
    funext i; simp [blind_eq,mulVec_diagonal,step,ite_mul]
  rw [potential,he,mulVec_mulVec,push hz hr (raw_kernel _ _)]

theorem raw_gain (a : Lift α) (B : Finset α) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    gain z (raw a B) =
      2*(∑ i, ∑ j, d a i * d a j * res B z (route a.perm) i j) -
        ∑ i, d a i ^ 2 * blind B i i := by
  let X := raw a B
  have he (i : α) : (∑ j, d a i * d a j * res B z (route a.perm) i j) =
      d a i * potential z X i := by
    rw [raw_potential _ _ hz,mulVec,dotProduct,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [he,gain,raw_pair,raw_work,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrFun (bellman hz (raw_sub a B)) i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,raw_mul,raw_drift] at hi
  by_cases hs : i ∈ B <;> simp [step,hs,blind_eq,X] at hi ⊢ <;>
    first | simp [hi] | linear_combination -2*d a i*hi

end Dyson.Core.Arc
