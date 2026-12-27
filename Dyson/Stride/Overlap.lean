module
public import Dyson.Stride.Reverse
public import Dyson.Stride.Cross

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

def label (g : Grid L s) : Marks L := fun a => dest (upper g a)
def trip (g : Grid L s) (j : ℕ) : Scheme L := fun a x =>
  Flood.run g.p a.2 (upper g a) (lower g a) x j

def miss (g : Grid L s) (hh : 0 ≤ h) (j : ℕ) :=
  g.lot hh fun a => ∑ x, max (P g.p ((2*j+1)*g.n) (label g a x) x -
      trip g j a x (label g a x) x) 0

variable {g₀ : Grid L s} {a₀ : Play L}

theorem onGrid.split (ha : onGrid g₀ a₀) (x : Site L) (j : ℕ) :
    trip g₀ j a₀ x = trail g₀ false (j+1) a₀ x *
      (trail g₀ false j (invert g₀ a₀) (label g₀ a₀ x))ᵀ := by
  have hx : ∀ j, trip g₀ (j+2) a₀ x =
      entry g₀ g₀.n a₀ x * extra g₀ a₀ x * trip g₀ j a₀ x *
      extra g₀ a₀ x * entry g₀ g₀.n a₀ x := by
    intro n
    rw [ha.whole]
    unfold trip Flood.run extra midpoint
    rw [pow_succ,pow_succ' _ n];simp only [Matrix.mul_assoc]
  induction j using Nat.twoStepInduction with
  | zero => simp [trip,Flood.run,trail,ha.whole,midpoint]
  | one => simp [label,trip,Flood.run,trail,ha.whole,ha.rev_entry,extra,midpoint,Matrix.mul_assoc]
  | more j ih _ =>
    rw [hx,ih]
    simp only [trail,label,Bool.false_eq_true,Bool.not_false,Bool.not_true,
      ↓reduceIte,ha.rev_entry,ha.rev_extra,ha.whole,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.mul_assoc]

theorem onGrid.undo (ha : onGrid g₀ a₀) (x : Site L) :
    label g₀ (invert g₀ a₀) (label g₀ a₀ x) = x := by
  simp only [label,ha.rev.1,dest_reverse]

theorem onGrid.reprice (ha : onGrid g₀ a₀) (E : Scheme L) (n : ℕ) :
    Flood.loss (sectionAt (fun x => E (invert g₀ a₀) (label g₀ a₀ x)) 1) (mapAt g₀.p n 1) =
      Flood.loss (sectionAt (E (invert g₀ a₀)) (label g₀ (invert g₀ a₀)))
        (mapAt g₀.p n (label g₀ (invert g₀ a₀))) := by
  rw [Flood.loss,Flood.loss]
  conv => rhs;rw [← Equiv.sum_comp (label g₀ a₀)]
  simp only [sectionAt,mapAt,Matrix.of_apply,ha.undo,Equiv.Perm.one_apply]

end Dyson.Stride
