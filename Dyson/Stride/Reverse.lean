module
public import Dyson.Stride.Chain

@[expose] public section
noncomputable section
namespace Dyson.Stride
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open Dyson.Flood
open Dyson.Reservoir
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

variable {g₀ : Grid L s} {a₀ : Play L}

def invert (g : Grid L s) (a : Play L) := Rotation.spin g.n (a.1.reverse,a.2)

theorem invert_avg (g : Grid L s) (hh : 0 ≤ h) (f : Play L → ℝ) :
    g.lot hh (fun a => f (invert g a)) = g.lot hh f :=
  (Rotation.reflect g.p (g.n+g.n) hh (fun a => f (Rotation.spin g.n a))).trans
    (Rotation.exchange ..)

theorem onGrid.inverted (ha : onGrid g₀ a₀) :
    invert g₀ a₀ = ((upper g₀ a₀).reverse ++ (lower g₀ a₀).reverse,midpoint g₀ a₀) := by
  have he : a₀.1.reverse = (lower g₀ a₀).reverse ++ (upper g₀ a₀).reverse := by
    rw [← List.reverse_append,upper,lower,List.take_append_drop]
  have hf : (lower g₀ a₀).reverse.length = g₀.n := by simp [ha.length.2]
  have hu : travel a₀.2 (lower g₀ a₀).reverse = midpoint g₀ a₀ :=
    (back_iff ..).mpr ha.round
  unfold invert Rotation.spin
  simp only [he]
  rw [show ∀ r : Story L, ((lower g₀ a₀).reverse ++ r).drop g₀.n = r from
      fun r => by simpa only [hf] using List.drop_left (l₁:=(lower g₀ a₀).reverse) (l₂:=r),
    show ∀ r : Story L, ((lower g₀ a₀).reverse ++ r).take g₀.n = (lower g₀ a₀).reverse from
      fun r => by simpa only [hf] using List.take_left (l₁:=(lower g₀ a₀).reverse) (l₂:=r),hu]

theorem onGrid.rev (ha : onGrid g₀ a₀) :
    upper g₀ (invert g₀ a₀) = (upper g₀ a₀).reverse ∧
    lower g₀ (invert g₀ a₀) = (lower g₀ a₀).reverse ∧
    midpoint g₀ (invert g₀ a₀) = a₀.2 := by
  have hf : (upper g₀ a₀).reverse.length = g₀.n := by simp [ha.length.1]
  rw [midpoint,ha.inverted]
  have h₁ := List.take_left (l₁:=(upper g₀ a₀).reverse) (l₂:=(lower g₀ a₀).reverse)
  have h₂ := List.drop_left (l₁:=(upper g₀ a₀).reverse) (l₂:=(lower g₀ a₀).reverse)
  rw [hf] at h₁ h₂
  unfold upper lower at h₁ h₂
  simp only [upper,lower,h₁,h₂,midpoint,travel_back,and_self]

theorem onGrid.whole (ha : onGrid g₀ a₀) (x : Site L) :
    entry g₀ g₀.n a₀ x = course g₀.p (midpoint g₀ a₀) (lower g₀ a₀) := by
  simp only [entry,List.take_of_length_le ha.length.2.le]

theorem onGrid.rev_entry (ha : onGrid g₀ a₀) (x : Site L) :
    entry g₀ g₀.n (invert g₀ a₀) x =
      (course g₀.p (midpoint g₀ a₀) (lower g₀ a₀))ᵀ := by
  have hl := ha.length.2
  rw [← backwards,ha.round]
  simp only [entry,ha.rev.2.1,ha.rev.2.2,List.take_of_length_le
    (by rw [List.length_reverse,hl] : (lower g₀ a₀).reverse.length ≤ g₀.n)]

theorem onGrid.rev_extra (ha : onGrid g₀ a₀) (x : Site L) :
    extra g₀ (invert g₀ a₀) (dest (upper g₀ a₀) x) = (extra g₀ a₀ x)ᵀ := by
  unfold extra;rw [ha.rev.1,← backwards,ha.inverted]
  simp [travel,midpoint]

theorem onGrid.quarter (ha : onGrid g₀ a₀) (hn : n+n = g₀.n) (x y : Site L) :
    course g₀.p (midpoint g₀ a₀) (lower g₀ a₀) =
      entry g₀ n a₀ x * (entry g₀ n (invert g₀ a₀) y)ᵀ := by
  let r := lower g₀ a₀
  let t := r.take n
  let w := r.drop n
  have hw : w.length = n := by
    rw [show w = (lower g₀ a₀).drop n from rfl,List.length_drop,ha.length.2];omega
  have he : t++w = r := List.take_append_drop ..
  have hr : r.reverse.take n = w.reverse := by
    conv => lhs;rw [← he,List.reverse_append]
    simpa only [List.length_reverse,hw] using List.take_left (l₁:=w.reverse) (l₂:=t.reverse)
  have hb : travel (travel (midpoint g₀ a₀) t) w = a₀.2 := by
    rw [← travel_join,he];exact ha.round
  unfold entry
  rw [ha.rev.2.2,ha.rev.2.1]
  change course _ _ r = course _ _ t * (course _ _ (r.reverse.take n))ᵀ
  rw [hr,← hb,backwards,Matrix.transpose_transpose,← Flood.join,he]

end Dyson.Stride
