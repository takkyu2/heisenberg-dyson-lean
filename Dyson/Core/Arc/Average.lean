module
public import Dyson.Core.Arc.Gain

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

theorem part_gain (a : Lift α) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∑ B, part z (move a.perm) B * gain z (raw a B) = 4 * X2 a.perm z (d a) := by
  have he (B) := raw_gain a B hz
  rw [X2_eq]
  simp only [he,mul_sub,Finset.sum_sub_distrib,mul_left_comm (part _ _ _) 2,
    ← Finset.mul_sum]
  have h₁ : (∑ B, part z (move a.perm) B *
          (∑ i, ∑ j, d a i * d a j * res B z (route a.perm) i j)) =
      ∑ i, ∑ j, d a i * d a j * C a.perm z i j := by
    simp only [C_eq _ hz,pointed,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ B, part z (move a.perm) B * ∑ i, d a i ^ 2 * blind B i i) =
      ∑ i, d a i ^ 2 * chargeAt a.perm z i := by
    simp only [Finset.mul_sum,mul_left_comm (part _ _ _) (_ ^ 2)]
    rw [sum_comm]
    simp only [← Finset.mul_sum,blind_part,ite_true]
  rw [h₁,h₂]
  ring

namespace Experiment
variable {t : Trial α Ω} (a : Experiment t)

theorem pure (q : Experiment t) : Pin.Pure t := fun r => by rw [q.record]; rfl

def value (z : ℝ) (r : Ω) (B : Finset α) := gain z (a.fresh B (t.view B r))

theorem resample (hz : z ∈ Set.Ico (0:ℝ) 1) (B : Finset α) :
    ∑ r, t.wt r * (part z (t.wire r) B * a.value z r B) =
      ∑ r, t.wt r * (part z (t.wire r) B * gain z (raw (a.path r) B)) := by
  have he (r : Ω) (c : ℝ) : (t.fresh B r).average (fun X => (op B z X).det * c) =
      (op B z (t.fresh B r).kernel).det * c := by
    simp only [mul_comm _ c,(t.fresh B r).prior.scale,det_exact]
  have h₁ := transfer_part t B z (fun r _ => gain z (a.fresh B r)) (fun r => he r _)
  have h₂ := a.exact B (fun r X => Pin.coeff z (t.wire r) B * score z X) (fun _ => score_test _ _)
  have ht (r : Ω) : Pin.coeff z (t.wire (t.view B r)) B = Pin.coeff z (t.wire r) B := by
    rw [Pin.coeff,Pin.coeff,mark_seen (t.seen B r)]
  have hr (r : Ω) : score z (raw (a.path r) B) =
      (op B z (arrow (t.wire r))).det * gain z (raw (a.path r) B) := by
    rw [score_eq hz (raw_sub _ _),a.record,arrow_move,disc_det _ _ _ (raw_kernel _ _)]
  have hf (r : Ω) : score z (a.fresh B r) =
      (op B z (t.fresh B r).kernel).det * gain z (a.fresh B r) := by
    rw [score_eq hz,disc_det _ _ _ (a.transition _ _)]
    rw [a.transition]; exact cut_sub (t.fresh _ _).submarkov _
  simp only [ht,hr,hf] at h₂
  refine h₁.trans (h₂.symm.trans ?_)
  simp only [part,op,mul_assoc]

theorem assess_eq (hz : z ∈ Set.Ico (0:ℝ) 1) :
    assess t z ∅ (a.value z) =
      (∑ r, t.wt r * (4 * X2 (a.path r).perm z (d (a.path r)))) /
        ∑ r, t.wt r * (trace (W (a.path r).perm z)).re := by
  rw [assess,field_total a.pure,count_part]
  simp only [a.resample hz]
  rw [sum_comm]
  simp only [← Finset.mul_sum,a.record,part_gain _ hz]
  rfl

end Experiment

end Dyson.Core.Arc
