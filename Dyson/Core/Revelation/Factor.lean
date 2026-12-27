module
public import Dyson.Core.Revelation.Interpolate

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def seed (a : Lift α) (z u : ℝ) (c : Cycle a) :=
  z^(length a c) * Real.exp (u * displacement a c)
def vacancy (a : Lift α) (z u : ℝ) (B : Finset α) :=
  (1 - z • (blind B * Network.wire u a)).det
def markAt (a : Lift α) (z u : ℝ) (B : Finset α) (i : α) :=
  if i ∈ B then 0 else z*Real.exp (u*d a i)

theorem vacancy_signed (a : Lift α) (z u : ℝ) (B : Finset α) :
    vacancy a z u B = signed a (markAt a z u B) := by
  have he : z • (blind B * Network.wire u a) =
      diagonal (markAt a z u B) * route a.perm := by
    ext i j
    rw [Matrix.smul_apply,blind_left,Matrix.diagonal_mul,smul_eq_mul]
    simp only [Network.wire,route,Matrix.of_apply,markAt,d]
    split_ifs <;> ring
  rw [vacancy,he,det_one_sub_mul_comm]; rfl

theorem packet_eq (a : Lift α) (z u : ℝ) (S : Finset (Cycle a)) (c : Cycle a) :
    packet a (markAt a z u (sites a S)) c = if c ∈ S then 0 else seed a z u c := by
  split
  · next hc =>
    obtain ⟨i,rfl⟩ := orbit_surjective a c
    apply prod_eq_zero (mem_sites.mpr (mem_singleton_self _))
    simp [markAt,hc]
  · next hc =>
    have he : packet a (markAt a z u (sites a S)) c =
        ∏ i ∈ sites a {c}, z * Real.exp (u*d a i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [markAt,ite_eq_right (fun hh =>
        hc ((mem_singleton.mp (mem_sites.mp hi)) ▸ mem_sites.mp hh))]
    rw [he,prod_mul_distrib,prod_const,sites_size,← Real.exp_sum,← Finset.mul_sum]
    change _ * Real.exp (u*shift a (sites a {c})) = _
    rw [sites_shift,sum_singleton,sum_singleton,seed]

theorem vacancy_eq (a : Lift α) (z u : ℝ) (S : Finset (Cycle a)) :
    vacancy a z u (sites a S) = ∏ c ∈ univ \ S, (1 - seed a z u c) := by
  rw [vacancy_signed,signed_eq,cycles,← prod_sdiff (subset_univ S)]
  simp only [packet_eq]
  have h₁ : ∏ c ∈ S, (1 - if c ∈ S then 0 else seed a z u c) = 1 :=
    prod_eq_one fun _ hc => by rw [ite_eq_left hc,sub_zero]
  rw [h₁,mul_one]
  exact prod_congr rfl fun _ hc => by rw [ite_eq_right (mem_sdiff.mp hc).2]

theorem part_vacancy (a : Lift α) (z : ℝ) (B : Finset α) :
    part z (move a.perm) B = (if Closed a B then
      (inside a B).card * (z^B.card * vacancy a z 0 B) else 0) := by
  rw [part,Pin.coeff,Pin.mark,candidate,arrow_move,remain,← Matrix.mul_smul,det_one_sub_mul_comm,
    Matrix.smul_mul,vacancy,wire_zero,frozen_card]
  split <;> ring

end Dyson.Core.Revelation
