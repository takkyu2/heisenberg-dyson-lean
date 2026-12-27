module
public import Dyson.Patch.Density

@[expose] public section
noncomputable section
namespace Dyson.Patch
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
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
open Dyson.Return (backAt back_stock center_bound guard_all)
open Dyson.Census (Shield Under)
open Dyson.Growth (radius_size factor_size factor_nn)
open Dyson.Link (fill ext_post)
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
variable {a₁ : T.Law} {i₁ j₁ x₁ y₁ z₁ : T.Point}

def node (T : World C) (a : T.Law) (y : T.Point) : T.Point :=
  if h : (openBox T.s a.2 y).Nonempty then
    (exists_min_image _ (fun z => localEnergy T (a,z)) h).choose else y

theorem node_spec (h : Ordinary 10 T a₁ x₁) (hy : Near x₁ y₁ (9*radius T.s)) :
    Near y₁ (node T a₁ y₁) (span T.s) ∧ node T a₁ y₁ ∉ a₁.2 ∧
    localEnergy T (a₁,node T a₁ y₁) ≤ budget 10 T (a₁,x₁)^2 := by
  have hU := (h.move (m:=0) hy (by omega)).under
  have hc : volume T.s ≤ (openBox T.s a₁.2 y₁).card := T.shape.plenty hU
  have hn := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((vol_pos _).trans_le hc))
  have ht := (exists_min_image _ (fun z => localEnergy T (a₁,z)) hn).choose_spec
  rw [node,dite_eq_left hn]
  obtain ⟨he,hf⟩ := mem_sdiff.mp ht.1
  refine ⟨he,hf,?_⟩
  rw [← mul_le_mul_iff_left₀ (vol_pos T.s),budget_sq]
  apply le_trans (mul_le_mul_of_nonneg_left hc (energy_nn ..))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum ht.2).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => energy_nn ..)
  intro z hz
  exact (hy.trans (mem_ball.mp (mem_sdiff.mp hz).1)).mono (by have := T.control.room;omega)

theorem divide_near (hy : Near x y R) (hk : Near x y (n+m)) :
    ∃ z, Near x z R ∧ Near x z n ∧ Near z y m := by
  have h : Near x y (min R (n+m)) := by
    rcases min_choice R (n+m) with he|he <;> rwa [he]
  obtain ⟨v,hv,rfl⟩ := near_iff.mp h
  let w : Geometry.Point := fun i => max (-(n:ℤ)) (min (v i) (n:ℤ))
  refine ⟨x+proj L w,near_iff.mpr ⟨w,?_,rfl⟩,near_iff.mpr ⟨w,?_,rfl⟩,
    near_iff.mpr ⟨v-w,?_,by rw [map_sub];abel⟩⟩
  all_goals
    intro i;have hi := hv i
    simp only [w,Pi.zero_apply,Pi.sub_apply] at *
    omega

def center (T : World C) (a : T.Law) (y : T.Point) := T.F a (node T a y)

theorem center_step (h : Ordinary 10 T a₁ x₁)
    (hy : Near x₁ y₁ (9*radius T.s)) (hz : Near x₁ z₁ (9*radius T.s))
    (hd : Near y₁ z₁ (span T.s)) :
    |center T a₁ y₁-center T a₁ z₁| ≤ 4*budget 10 T (a₁,x₁) := by
  obtain ⟨ha,hb,hc⟩ := node_spec h hy
  obtain ⟨hd',he,hf⟩ := node_spec h hz
  have hr := T.control.room
  have ho := T.shape.share h.valid.1 h.under ((hy.trans ha).mono (by omega))
    ((hz.trans hd').mono (by omega)) hb he ((ha.symm.trans (hd.trans hd')).mono (by omega))
  simpa only [center,sqrt_sq (budget_nn ..)] using ho.inside hc hf

theorem center_chain (h : Ordinary 10 T a₁ x₁)
    (hy : Near x₁ y₁ (9*radius T.s)) (ht : Near x₁ y₁ (n*span T.s)) :
    |center T a₁ x₁-center T a₁ y₁| ≤ 4*n*budget 10 T (a₁,x₁) := by
  induction n generalizing y₁ with
  | zero =>
    rw [zero_mul] at ht
    obtain ⟨v,hv,rfl⟩ := near_iff.mp ht
    have he : v = 0 := by
      ext i;have := hv i;simp only [Pi.zero_apply] at *;omega
    simp [he]
  | succ n ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨z,hz,hn,hk⟩ := divide_near hy ht
    apply (abs_sub_le _ (center T a₁ z) _).trans
    apply (add_le_add (ih hz hn) (center_step h hz hy hk)).trans_eq
    push_cast;ring

end Dyson.Patch
