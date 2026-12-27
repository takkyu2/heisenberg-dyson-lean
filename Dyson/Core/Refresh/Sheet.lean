module
public import Dyson.Core.Arch.Tape
public import Dyson.Core.Located.Positive
public import Dyson.Core.Arc.Limit

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

def weave (a : ι → Edge L) (w : Bits ι) (r : List ι) : Strip L :=
  r.map fun i => (a i,w i)

def logbook (x : Sheet (Edge L) n) := weave Prod.snd x (dates n (sweep L))

theorem weave_sub (a : ι → Edge L) {r : List ι} {i : ι} (hi : i ∉ r)
    (w : Bits ι) (b : Bool) :
    weave a (sub i b w) r = weave a w r := by
  apply List.map_congr_left
  intro j hj
  rw [sub_other (show j ≠ i by rintro rfl;exact hi hj)]

theorem logbook_append (x : Sheet (Edge L) n) (y : Bits (Edge L)) :
    logbook (Layer.append y x) = logbook x ++ weave id y (sweep L) := by
  simp only [logbook,weave,dates_succ,List.map_append,List.map_map]
  congr 1
  · exact List.map_congr_left fun i _ => Prod.ext rfl (congrFun (append_first y x i.1) i.2)
  exact List.map_congr_left fun e _ => Prod.ext rfl (congrFun (append_last y x) e)

theorem loop_avg (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : l.Nodup) (F : Strip L → ℝ) :
    ∑ i, (Batch.run hp l).trial.wt i * F (loop hp l i) =
    avg (fun _ => p) fun x => F (weave id x l) := by
  induction l generalizing F with
  | nil =>
    change (∑ _ : Unit, (1:ℝ)*F []) = avg _ (fun _ => F [])
    rw [avg_const];simp
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    change (∑ i : Bool × (Batch.run hp l).Ω, Exposure.chance p i.1 *
      (Batch.run hp l).trial.wt i.2 * F ((e,i.1)::loop hp l i.2)) = _
    rw [Fintype.sum_prod_type,cases_avg _ e]
    rw [Fintype.sum_bool]
    simp only [mul_assoc,Exposure.chance,ite_true,Bool.false_eq_true,ite_false]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    rw [ih hl (fun u => F ((e,true)::u)),ih hl (fun u => F ((e,false)::u)),add_comm]
    have aux (x : Bits (Edge L)) (b : Bool) :
        weave id (sub e b x) (e::l) = (e,b)::weave id x l := by
      change (e,sub e b x e)::weave id (sub e b x) l = _
      rw [Switches.sub_self,weave_sub _ he]
    simp only [aux]

theorem tape_avg (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (F : Strip L → ℝ) :
    ∑ i, (many L hp n).trial.wt i * F (tape L hp n i) =
    avg (fun _ => p) fun x : Sheet (Edge L) n => F (logbook x) := by
  induction n generalizing F with
  | zero =>
    change (∑ _ : Unit, (1:ℝ)*F []) = _
    simp only [logbook,weave,dates,List.finRange_zero,List.flatMap_nil,List.map_nil,avg_const]
    simp
  | succ n ih =>
    change (∑ i : (many L hp n).Ω × (Batch.run hp (sweep L)).Ω,
      (many L hp n).trial.wt i.1 * (Batch.run hp (sweep L)).trial.wt i.2 *
      F (tape L hp n i.1 ++ loop hp (sweep L) i.2)) = _
    rw [Fintype.sum_prod_type,avg_append (fun _ : Edge L => p)]
    simp only [logbook_append,mul_assoc,← Finset.mul_sum]
    have aux (r : Strip L) := loop_avg hp (l:=sweep L) (nodup_toList _) (fun u => F (r ++ u))
    simp only [aux]
    exact ih (fun u => avg (fun _ => p) fun y => F (u ++ weave id y (sweep L)))

end Dyson.Core.Refresh
