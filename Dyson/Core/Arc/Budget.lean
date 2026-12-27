module
public import Dyson.Core.Arc.Gradient
public import Dyson.Core.Arc.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dilute Sweeps Pass
namespace Experiment
variable {t : Trial α Ω} {u : Trial α Ψ} {a : Experiment t} {b : Experiment u}

def Good (a : Experiment t) := ∀ B r, Sound (a.fresh B r)

theorem Good.join (ha : a.Good) (hb : b.Good) : (a.join b).Good :=
  fun _ _ => (ha _ _).splice (hb _ _)

theorem good_start (α : Type) [Fintype α] [DecidableEq α] : (start α).Good :=
  fun _ _ => sound_raw _ _

theorem good_coin (hL : 3 ≤ L) (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (coinGate hL e hp).Good := by
  intro B r
  change Sound (obscure e p B r)
  rw [obscure]
  split
  · exact (sound_raw _ _).blend (sound_raw _ _) hp
  exact sound_raw _ _

theorem good_tour (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (l : List (Edge L)) :
    (tour hL hp l).Good := by
  induction l with
  | nil => exact good_start _
  | cons e l ih => rw [tour]; exact (good_coin hL e hp).join ih

theorem good_schedule (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (schedule hL hp n).Good := by
  induction n with
  | zero => exact good_start _
  | succ n ih => rw [schedule]; exact ih.join (good_tour _ _ _)

def layerAt (a : Experiment t) (r : Ω) (B : Finset α) := a.fresh B (t.view B r)

theorem forward_sub (a : Experiment t) (r : Ω) (B : Finset α) :
    Submarkov (kernel (a.layerAt r B)) := by
  rw [layerAt,a.transition]; exact cut_sub (t.fresh _ _).submarkov _

theorem backward_sub (a : Experiment t) {U : Finset α → Ω → M α} (hu : Envelope t U)
    (r : Ω) (B : Finset α) : Submarkov (kernel (a.layerAt r B))ᵀ := by
  refine ⟨fun i j => (a.forward_sub r B).nonneg j i,fun i => ?_⟩
  apply le_trans _ ((hu.flow B (t.view B r)).backward.total i)
  refine sum_le_sum fun j _ => ?_
  rw [transpose_apply,transpose_apply,layerAt,a.transition,blind_left]
  split
  · exact (hu.flow _ _).forward.nonneg _ _
  exact (hu.fresh _ _ _ _).2

theorem Good.budget (ha : a.Good) {U : Finset α → Ω → M α} (hu : Envelope t U)
    (hz : z ∈ Set.Ico (0:ℝ) 1) :
    assess t z ∅ (fun r B =>
      let X := a.layerAt r B
      variation X (potential z X) + (1-z)*norm2 (potential z X)) ≤
      5 * assess t z ∅ (a.value z) + 8 * assess t z ∅ (fun r B => work (a.layerAt r B)) := by
  rw [← assess_scale,← assess_scale,← assess_add]
  apply assess_mono _ _ (Set.Ico_subset_Icc_self hz)
  intro r B _
  have hX : Sound (a.layerAt r B) := ha _ _
  have h₁ := hX.variation hz (a.forward_sub r B) (a.backward_sub hu r B)
  have h₂ := hX.bound hz (a.forward_sub r B)
  change _ ≤ 5 * gain z (a.layerAt r B) + _
  linarith

end Experiment

end Dyson.Core.Arc
