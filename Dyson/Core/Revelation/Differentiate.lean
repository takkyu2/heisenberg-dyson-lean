module
public import Dyson.Core.Revelation.Duet

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

def retract (d : ι → ℝ) (f : Finset ι → ℝ) (S : Finset ι) :=
  ∑ i ∈ S, d i * (f S - f (S.erase i))

theorem retract_insert (d : ι → ℝ) (f : Finset ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    retract d f (insert i S) = d i * (f (insert i S)-f S) +
      retract d (fun U => f (insert i U)) S := by
  rw [retract,sum_insert hi,erase_insert hi,retract]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm]

theorem flip_splitting (p : ι → ℝ) (f : Finset ι → ℝ) {i : ι} {U : Finset ι}
    (hi : i ∉ U) : flip p (insert i U) f = (1-p i)*flip p U f +
      p i*flip p U (fun S => f (insert i S)) := by
  rw [flip_split p f hi]
  simp only [flip,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem flip_step (p d : ι → ℝ) (f : Finset ι → ℝ) {i : ι} {U : Finset ι} (hi : i ∉ U) :
    flip p (insert i U) (retract d f) = (1-p i)*flip p U (retract d f) +
      p i * flip p U (retract d (fun S => f (insert i S))) +
      d i * p i * (flip p U (fun S => f (insert i S)) - flip p U f) := by
  rw [flip_splitting _ _ hi]
  simp only [flip,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sub]
  refine sum_congr rfl fun S hS => ?_
  rw [retract_insert d f (fun hh => hi (mem_powerset.mp hS hh))]
  ring

theorem flip_rate (p : ℝ → ι → ℝ) (d : ι → ℝ) (u : ℝ)
    (hp : ∀ i, HasDerivAt (fun t => p t i) (d i*p u i) u) (U : Finset ι) (f : Finset ι → ℝ) :
    HasDerivAt (fun t => flip (p t) U f) (flip (p u) U (retract d f)) u := by
  induction U using Finset.induction_on generalizing f with
  | empty => simpa [flip,retract,ticket] using hasDerivAt_const u (f ∅)
  | @insert i U hi ih =>
    have he := (((hp i).const_sub 1).mul (ih f)).add ((hp i).mul (ih (fun S => f (insert i S))))
    rw [flip_step _ _ _ hi]
    simp only [flip_splitting _ _ hi]
    simp only [Pi.mul_def,Pi.add_def] at he
    convert he using 1
    ring

def flow (a : Lift α) (z : ℝ)
    (f : Finset (Cycle a) → Finset (Cycle a) → ℝ) (u : ℝ) :=
  ∑ T, z^(sites a T).card * flip (seed a z u) (univ \ T) (f T)

def div (a : Lift α) (f : Finset (Cycle a) → Finset (Cycle a) → ℝ) :=
  fun T => retract (fun i => (displacement a i:ℝ)) (f T)

theorem seed_rate (a : Lift α) (z u : ℝ) (i : Cycle a) :
    HasDerivAt (fun t => seed a z t i) (displacement a i * seed a z u i) u := by
  unfold seed
  convert (((hasDerivAt_id' u).mul_const (displacement a i:ℝ)).exp.const_mul
    (z^(length a i))) using 1
  ring

theorem flow_rate (a : Lift α) (z u : ℝ) (f : Finset (Cycle a) → Finset (Cycle a) → ℝ) :
    HasDerivAt (flow a z f) (flow a z (div a f) u) u := by
  unfold flow div
  exact HasDerivAt.fun_sum fun T _ =>
    (flip_rate _ _ u (seed_rate a z u) _ _).const_mul _

theorem flow_two (a : Lift α) (z u : ℝ) (f : Finset (Cycle a) → Finset (Cycle a) → ℝ) :
    iteratedDeriv 2 (flow a z f) u = flow a z (div a (div a f)) u := by
  have he : deriv (flow a z f) = flow a z (div a f) := funext fun t =>
    (flow_rate _ _ _ _).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  exact (flow_rate _ _ _ _).deriv

end Dyson.Core.Revelation
