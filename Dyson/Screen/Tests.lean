module
public import Dyson.Screen.Stage

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

theorem test_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (D : M ι) (P : Matrix ι (Site L) ℝ) (Q : Matrix (Site L) ι ℝ) :
    Test (fun X : Aug (Site L) => c*(D + P * kernel X * Q).det) := by
  let U := Matrix.of (fun i j => Sum.elim (P i) (fun _ : Unit => 0) j)
  let V := Matrix.of (fun i j => Sum.elim (fun k => Q k j) (fun _ : Unit => 0) i)
  refine ⟨ι,inferInstance,inferInstance,c,D,U,V,fun X => ?_⟩
  have hh : P * kernel X * Q = U * X * V := by
    ext
    simp [Matrix.mul_apply,Fintype.sum_sum_type,U,V,kernel_apply]
  dsimp only;rw [hh]

theorem test_disc (z c : ℝ) : Test (fun X : Aug (Site L) => c*(disc z X).det) := by
  simpa only [disc,Matrix.smul_mul,one_mul,mul_one,neg_mul,neg_smul,sub_eq_add_neg] using
    test_kernel (L:=L) c 1 ((-z) • (1 : M (Site L))) 1

theorem scale_test {f : Aug (Site L) → ℝ} (hf : Test f) (c : ℝ) :
    Test (fun X => c*f X) := by
  obtain ⟨ι,i,j,u,D,P,Q,h⟩ := hf
  exact ⟨ι,i,j,c*u,D,P,Q,fun X => by dsimp only;rw [h,mul_assoc]⟩

theorem recorded_coeff (z : ℝ) (r : Story L) (B : Finset (Site L)) :
    Pin.coeff z (Exposure.move (dest (record B r))) B = Pin.coeff z (Exposure.move (dest r)) B := by
  rw [Pin.coeff,Pin.coeff]
  congr 1
  exact Pin.mark_seen (fun i hi => ⟨recorded r hi,by simp [Exposure.clear,Exposure.move]⟩)

theorem raw_part (z : ℝ) (r : Story L) (B : Finset (Site L)) :
    Pin.coeff z (Exposure.move (dest r)) B * (disc z (raw (roll r) B)).det =
      Pin.part z (Exposure.move (dest r)) B := by
  rw [disc_det z _ _ (raw_kernel _ _),Pin.part,Exposure.arrow_move];rfl

end Dyson.Screen
