module
public import Dyson.Core.Layer.Local
public import Dyson.Core.Layer.Law

@[expose] public section
noncomputable section
namespace Dyson.Core.Layer
open Finset Matrix Function HalfPlane Network PortsMix Switches Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι A : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable [Fintype A] [DecidableEq A] {L n m k : ℕ} {s p : ℝ}
variable [NeZero L] {h z : ℝ}
variable {Y : Type} [Fintype Y] {K ε : ℝ}
variable {F : Y → Scenario L k → ℝ} {T : Y → Finset (Edge L)}

variable [NeZero k]

def totalView (F : Y → Scenario L k → ℝ) (x : Scenario L k) := ∑ y, F y x

def deviation (F : Y → Scenario L k → ℝ) (ε a : ℝ) (x : Scenario L k) :=
  if ε*Fintype.card Y ≤ |totalView F x-a| then (1:ℝ) else 0

theorem Local.tail (H : Local F T K) (hL : 2 ∣ L) (hs : 0 ≤ s)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hv : 0 < (Fintype.card Y:ℝ)) :
    observe s h (deviation F ε (observe s h (totalView F))) ≤
      2*Real.exp 1*Real.exp (-(precision s K ε*h*Fintype.card Y)) := by
  have hd : Physical (shuffleDay hL) := cubic_day _
  apply le_of_tendsto (observe_limit hd hs h _)
  have ha := (Metric.tendsto_nhds.mp (observe_limit hd hs h (totalView F)))
    (ε/2*Fintype.card Y) (by have := he.1;positivity)
  filter_upwards [fine (k:=k) hs,ha] with m hm hm'
  have : NeZero m := ⟨hm.1.ne'⟩
  have hf : ε/2 ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  let E := (cubic (k*m) hL).panel
  have hr := C1 E hm.2 (field_range hh) (H.scope hs) hf hv hh (by positivity : 0 ≤ 12*s)
    (mesh_cost hs hh)
  rw [panel_mean] at hm' ⊢
  apply le_trans _ hr
  have hp := normal hm.2.1 (hm.2.2.trans (show (1:ℝ)/4 ≤ 1 by norm_num)) (Mark (k*m) L)
  apply mean_mono E hp (field_range hh).1
  intro x
  let a := mean E (fun _ => s/((k*m:ℕ):ℝ)) (fugacity (k*m) h)
    (fun u => totalView F (record u))
  have he' : |a - observe s h (totalView F)| < ε/2*Fintype.card Y := by
    rw [← Real.dist_eq];exact hm'
  change (if ε*Fintype.card Y ≤ |totalView F (record x)-observe s h (totalView F)|
    then (1:ℝ) else 0) ≤ if ε/2*Fintype.card Y ≤ |totalView F (record x)-a| then 1 else 0
  have hh' := abs_sub_le (totalView F (record x)) a (observe s h (totalView F))
  split_ifs <;> linarith

end Dyson.Core.Layer
