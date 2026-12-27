module
public import Dyson.Return.Depart

@[expose] public section
noncomputable section
namespace Dyson.Return
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp Dyson.Link
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor Size Fast dust)
open Dyson.Ramp (width)
open Dyson.Link (span charge row)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open Dyson.Pool
open Dyson.Core.Sweeps (steps within steps_le steps_symm steps_triangle)
open Dyson.Speed (boost bound bound_nn)
open Dyson.Cuts (jumps strike_nn)
open Dyson.Core.Islands (bottom bottom_spec bottom_small refuge)
open Dyson.Core.Watch (readAt)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
attribute [local irreducible] Geometry.ball
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}
variable {T : World C} {u : Spot T} {X Y Z : World C → ℝ}
variable {F G H : Local C} {P Q : Event C}
variable {u₀ v₀ : Geometry.Point} {D₀ : ℕ} {Z₀ : Finset (Site L)}
variable {a₀ : T.Law} {x₀ y₀ i₀ : T.Point} {l l' : Story T.L}

open Dyson.Core.Located (locate)

def island (g : Grid L s) (a : Play L) (x : Site L) :=
  if Well g a then bottom 0 (readAt (Post g a) x) else 0

theorem roof (hs : Base s) (hw : Well g a) (x : Site L) :
    Islands.Refuge (readAt (Post g a) x) (2*zone g a x) :=
  refuge (j:=zone g a x) (level hw x).2 (by have := (zone_min hs g a x).1;omega) (rise hw x).2

theorem island_le (hs : Base s) (g : Grid L s) (a : Play L) (x : Site L) :
    |island g a x| ≤ 2*fee g a x := by
  by_cases hw : Well g a
  · simpa [island,fee,Ledger.one,hw] using bottom_small 0 (roof hs hw x)
  simp [island,fee,Ledger.one,hw]

theorem island_zero (hp : Post g a x) : island g a x = 0 := by
  have h : readAt (Post g a) x 0 := by simpa [readAt,locate] using hp
  unfold island bottom
  split
  · split
    · rename_i hv; exact False.elim (hv.choose_spec.1.first h)
    rfl
  rfl

theorem descend (hs : Base s) (hw : Well g a) (hx : ¬ Post g a x)
    (hv : step 0 u₀) (hy : ¬ Post g a (locate x u₀)) :
    island g a x ≤ (u₀ 0:ℝ)+island g a (locate x u₀) := by
  have h : Walk (opp (readAt (Post g a) x)) 0 u₀ :=
    (Geometry.Path.start (by simpa [opp,readAt,locate] using hx :
      opp (readAt (Post g a) x) 0)).more hv hy
  have h' : ¬ readAt (Post g a) (locate x u₀) 0 := by simpa [readAt,locate] using hy
  obtain ⟨i,_,hi,hm⟩ := bottom_spec 0 (roof hs hw _) h.first
  obtain ⟨j,hj,hk,_⟩ := bottom_spec 0 (roof hs hw _) h'
  have ht := Watch.travel hj u₀
  rw [add_zero] at ht
  have he := hm _ (h.trans (ht.mono fun z e => by
    simpa [opp,readAt,locate,map_sub,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using e))
  rw [island,island,ite_eq_left hw,ite_eq_left hw,← hi,← hk]
  exact_mod_cast (show i 0 ≤ u₀ 0+j 0 from he)

theorem ptr_step {v : Cubic.Site} (h : v ∈ Cubic.dirs) : step 0 (Bloch.ptr v) := by
  simp [Cubic.dirs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold step <;> decide +kernel

theorem descend_tick (hs : Base s) (hw : Well g a) (hx : ¬ Post g a x) (c : Tick L)
    (hy : ¬ Post g a (Gas.swap c x)) :
    island g a x ≤ Grain.increment c x+island g a (Gas.swap c x) := by
  have hL := g.p.wide
  by_cases he : inc c x = 0
  · rw [(inc_zero hL ..).mp he,Grain.increment,he];simp [Grain.axial]
  have hd : inc c x ∈ Cubic.dirs := by
    cases c with
    | none => exact False.elim (he rfl)
    | some e => exact (inc_cases hL e x).resolve_left he
  rw [← to_dest hL] at hy ⊢
  exact descend hs hw hx (ptr_step hd) hy

theorem island_tick (hs : Base s) (hw : Well g a) (hx : ¬ Post g a x) (c : Tick L)
    (hy : ¬ Post g a (Gas.swap c x)) :
    Grain.increment c x+island g a (Gas.swap c x)-island g a x = 0 := by
  have h₁ := descend_tick hs hw hx c hy
  have h₂ := descend_tick hs hw hy c (by rwa [swap_swap])
  rw [swap_swap,Grain.increment,inc_reverse,Grain.axial,Prod.fst_neg,Int.cast_neg] at h₂
  unfold Grain.increment Grain.axial at *
  linarith

end Dyson.Return
