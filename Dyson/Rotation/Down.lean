module
public import Dyson.Rotation.Transport

@[expose] public section
noncomputable section
namespace Dyson.Rotation
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Core.Revelation (Closed inside vacancy part_vacancy domain)
open Dyson.Core.Layer (phase phase_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}

abbrev SetL (L : ℕ) := Finset (Site L)

def occ (c : Tick L) (B : SetL L) : ℝ :=
  match c with
  | none => 0
  | some a => Labels.seen a.1 B + Labels.seen (tip a) B

def color (h : ℝ) (r : Story L) (f : SetL L → ℝ) :=
  ∑ B : SetL L, exp (-h)^B.card * f B * Ledger.one (travel B r = B)

theorem twice (h : ℝ) (r : Story L) (i : Site L) :
    Screen.density h r * Labels.draw h (dest r) (Labels.seen i) =
      2*color h r (Labels.seen i) := by
  rw [Screen.density,← roll_perm,Labels.product h (roll r),Labels.two]
  simp only [Revelation.domain,sum_filter,color]
  congr 1
  apply sum_congr rfl;intro B _
  change (if travel B r = B then _ else _) = _
  unfold Ledger.one;split_ifs <;> simp

theorem occ_two (h : ℝ) (r : Story L) (c : Tick L) :
    Screen.density h r * Labels.draw h (dest r) (occ c) = 2*color h r (occ c) := by
  cases c with
  | none =>
    change _ * Labels.draw _ _ (fun _ => 0) = _
    simp [Labels.draw_const,color,occ]
  | some a =>
    change _ * Labels.draw _ _ (Labels.seen a.1 + Labels.seen (tip a)) = _
    rw [map_add,mul_add,twice,twice]
    simp only [color,occ,mul_add,add_mul,sum_add_distrib]

theorem whole_two (h : ℝ) (r : Story L) :
    Screen.density h r * Labels.draw h (dest r) census = 2*color h r census := by
  have he : census = ∑ i, Labels.seen i (α:=Site L) := by
    funext B;rw [census,Finset.sum_apply]
  rw [he,map_sum,Finset.mul_sum]
  simp only [twice,color,Finset.sum_apply,mul_sum,Finset.sum_mul]
  rw [sum_comm]

end Dyson.Rotation
