module
public import Dyson.Core.Ledger.Blocks

@[expose] public section
noncomputable section
namespace Dyson.Core.Ledger
open Finset Matrix Function Filter Topology Layer Boundary FieldLaw Dyson.Core.Geometry Switches
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι Y : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype Y]
variable {L j n k m q : ℕ} [NeZero L] {s h t p c : ℝ}
variable {W f g : Bits ι → ℝ} {i j₀ : ι} {x y : Bits ι}
variable [NeZero k] {u : Sheet (Edge L) (k*m)} {b : Fin k} {v : Point}

open Sweeps

def part (y : Sheet (Edge L) m) := act (Prod.fst ∘ Prod.snd) (tip ∘ Prod.snd) y

theorem still (y : Sheet (Edge L) m) (x : Site L) (l : List (Fin m × Edge L))
    (hy : ∀ i ∈ l, y i → ¬Touch x i.2) : part y l x = x := by
  unfold part
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [act,Equiv.Perm.mul_apply]
    have ht := ih fun j hj => hy j (List.mem_cons_of_mem _ hj)
    by_cases hh : y i
    · obtain ⟨ha,hb⟩ := not_or.mp (hy i List.mem_cons_self hh)
      simp only [ite_eq_left hh, Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
      exact ht
    rw [ite_eq_right hh];exact ht

theorem single (y : Sheet (Edge L) m) (x : Site L) (a : Arm) (j : Fin m)
    (hy : y (j,here x a))
    (hu : ∀ i, y i → i.2 ∈ Set.range (monitor x) → i = (j,here x a)) :
    endMap day y x = across x a := by
  let i := (j,here x a)
  have hm : i ∈ dates m (sweep L) := by simp [dates,sweep,i]
  have hn := dates_fresh m (l:=sweep L) (nodup_toList _)
  have he : endMap day y = part y (dates m (sweep L)) := (act_dates _ _ _ _).symm
  obtain ⟨l,u,heq⟩ := List.append_of_mem hm
  rw [heq] at hn he
  rw [List.nodup_append,List.nodup_cons] at hn
  have h₁ : part y l x = x := still _ _ _ fun t ht h hit => hn.2.2 t ht i
    List.mem_cons_self (hu t h (monitor_base hit))
  have h₂ : part y u (across x a) = across x a := still _ _ _ fun t ht h hit =>
    hn.2.1.1 (by rw [show i = t from (hu t h (monitor_next a hit)).symm];exact ht)
  unfold part at h₁
  change y i at hy
  rw [he,part,act_append,act,Equiv.Perm.mul_apply,h₁,Equiv.Perm.mul_apply,ite_eq_left hy]
  change part y u (edgeSwap (here x a) x) = _
  rw [(ends x a).2,h₂]

theorem advance (v : Point) (hz : ¬Jam (monitor (proj L v)) b u) :
    endMap day (fragment u b) (proj L v) = proj L (move (heard (record u) b) v) := by
  have he (a : Arm) : heard (record u) b (nearEdge v a) ↔
      ∃ i : Fin m, fragment u b (i,here (proj L v) a) := by
    rw [heard,near_spec,fragment_mem]
  rw [move]
  split
  next hh =>
    rw [across_spec]
    obtain ⟨i,hi⟩ := (he _).mp hh.choose_spec
    exact single _ _ _ i hi fun _ hy ht =>
      fragment_false hz ht (monitor_base (ends _ _).1) hy hi
  next hh =>
    have ht : endMap day (fragment u b) = part (fragment u b) (dates m (sweep L)) :=
      (act_dates _ _ _ _).symm
    rw [ht]
    refine still _ _ _ fun i _ hy ha => ?_
    obtain ⟨a,heq⟩ := arms ha
    exact hh ⟨a,(he a).mpr ⟨i.1,by rw [heq];exact hy⟩⟩

theorem follow [NeZero m] (v : Point)
    (hz : ∀ b : Fin k, ¬Jam (monitor (proj L (scout (heard (record u)) v b.val))) b u) :
    endMap day u (proj L v) = proj L (scout (heard (record u)) v k) := by
  rw [grouped]
  suffices ∀ t ≤ k,
      partialRun (fun b : Fin k => endMap day (fragment u b)) t (proj L v) =
        proj L (scout (heard (record u)) v t) from this _ le_rfl
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [partialRun,dite_eq_left (show t<k from ht),Equiv.Perm.mul_apply,ih (by omega),
      scout,dite_eq_left (show t<k from ht)]
    exact advance _ (hz ⟨t,ht⟩)

end Dyson.Core.Ledger
