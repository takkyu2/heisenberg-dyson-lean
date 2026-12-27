module
public import Dyson.Core.Revelation.Curvature
public import Dyson.Core.Revelation.Spin

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

variable {S T : Finset ι} {w d : ι → ℝ}

theorem variance (d : ι → ℝ) (S : Finset ι) (x : ℝ) :
    4*(∑ T ∈ S.powerset, (x+∑ i ∈ T, d i)^2) =
      2^S.card * ((2*x+∑ i ∈ S, d i)^2 + bill d S) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [bill]; ring
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi]
    have he : (∑ T ∈ S.powerset, (x+∑ j ∈ insert i T, d j)^2) =
        ∑ T ∈ S.powerset, ((x+d i)+∑ j ∈ T, d j)^2 := by
      refine sum_congr rfl fun T h => ?_
      rw [sum_insert (fun hh => hi (mem_powerset.mp h hh)),add_assoc]
    rw [he,mul_add,ih,ih,card_insert_of_notMem hi,sum_insert hi,pow_succ (2:ℝ) S.card]
    unfold bill; rw [sum_insert hi]
    ring

def load (a : Lift α) (S : Finset (Cycle a)) := bill (fun i => (displacement a i:ℝ)) S
def full (a : Lift α) (B : Finset α) := load a (B.image (orbit a))

theorem full_sites (a : Lift α) (S : Finset (Cycle a)) : full a (sites a S) = load a S := by
  rw [full,collect_cycles]

theorem full_pos (a : Lift α) (B : Finset α) : 0 ≤ full a B := sum_nonneg fun _ _ => sq_nonneg _

theorem split_value (a : Lift α) (h : Closed a B) :
    (inside a B).card * full a B ≤ 4*∑ D ∈ inside a B, shift a D ^ 2 := by
  rw [← h.recover]
  generalize B.image (orbit a) = S
  have he : ((inside a (sites a S)).card:ℝ) = 2^S.card := by
    simpa using inside_sum a S (fun _ => (1:ℝ))
  rw [he,inside_sum,full_sites]
  simp only [sites_shift]
  have hf := variance (fun i => (displacement a i:ℝ)) S 0
  simp only [mul_zero,zero_add] at hf
  rw [hf]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem shift_four (a : Lift α) (h : Closed a B) :
    (inside a B).card * full a B ^ 2 ≤ 16*∑ D ∈ inside a B, shift a D ^ 4 := by
  have hn : 0 < ((inside a B).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,Subset.rfl⟩⟩)
  have he := pow_le_pow_left₀ (mul_nonneg hn.le (full_pos a B)) (split_value a h) 2
  have hf := sum_mul_sq_le_sq_mul_sq (inside a B) (fun _ => (1:ℝ)) (fun D => shift a D ^ 2)
  simp [← pow_mul] at hf
  apply le_of_mul_le_mul_left _ hn
  linarith

end Dyson.Core.Revelation
