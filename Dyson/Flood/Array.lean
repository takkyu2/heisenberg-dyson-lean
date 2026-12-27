module
public import Dyson.Flood.Gradient

@[expose] public section
noncomputable section
namespace Dyson.Flood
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

def sail (X : M (Site L)) (O : Site L → M (Site L)) : M (Site L) :=
  of fun x j => ∑ i, X x i * O x i j

def loss (X Y : M (Site L)) := ∑ x, ∑ i, |X x i - Y x i|
def cap (X : M (Site L)) (C : ℝ) := ∀ x i, X x i ∈ Set.Icc (0:ℝ) C
def traffic (X : M (Site L)) (i : Site L) := ∑ x, X x i

@[simp] theorem sail_app (X : M (Site L)) (O : Site L → M (Site L)) (x i : Site L) :
    sail X O x i = ∑ j, X x j * O x j i := rfl

theorem sail_const (X A : M (Site L)) : sail X (fun _ => A) = X*A := rfl

theorem sail_join (X : M (Site L)) (O Q : Site L → M (Site L)) :
    sail (sail X O) Q = sail X (fun x => O x * Q x) := by
  ext x i
  simp only [sail_app,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

theorem sail_right (X A : M (Site L)) (O : Site L → M (Site L)) :
    sail X O * A = sail X (fun x => O x * A) := sail_join X O (fun _ => A)

@[simp] theorem same_loss (X : M (Site L)) : loss X X = 0 := by simp [loss]

theorem via (X Y Z : M (Site L)) : loss X Z ≤ loss X Y + loss Y Z := by
  simp only [loss,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_sub_le ..

theorem flip (X Y : M (Site L)) : loss X Y = loss Y X := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => abs_sub_comm ..

theorem control (X Y : M (Site L)) (O Q : Site L → M (Site L)) :
    loss (sail X O) (sail Y Q) ≤ ∑ x, ∑ j, ∑ i, |X x j*O x j i - Y x j*Q x j i| := by
  apply sum_le_sum;intro x _
  rw [sum_comm (f:=fun j i => |X x j*O x j i - Y x j*Q x j i|)]
  simp only [sail_app,← sum_sub_distrib]
  exact sum_le_sum fun i _ => abs_sum_le_sum_abs ..

theorem contract (X Y : M (Site L)) (ho : ∀ x, Submarkov (O x)) :
    loss (sail X O) (sail Y O) ≤ loss X Y := by
  apply (control ..).trans
  apply sum_le_sum;intro x _
  apply sum_le_sum;intro j _
  simp only [← sub_mul,abs_mul,abs_of_nonneg ((ho x).nonneg ..),← Finset.mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) ((ho x).total j)

theorem fixed (X : M (Site L)) (O Q : Site L → M (Site L)) (h : ∀ x i, 0 ≤ X x i) :
    loss (sail X O) (sail X Q) ≤ ∑ i, ∑ x, X x i * ∑ j, |O x i j - Q x i j| := by
  apply (control ..).trans
  rw [sum_comm]
  simp only [← mul_sub,abs_mul,abs_of_nonneg (h ..),← Finset.mul_sum,le_refl]

end Dyson.Flood
