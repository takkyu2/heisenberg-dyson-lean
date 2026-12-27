module
public import Dyson.Rotation.Cost

@[expose] public section
noncomputable section
namespace Dyson.Flat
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
variable {f g : Site L → ℝ}

def walk (μ : Mesh L) (n : ℕ) (x : Site L) : Avg (Site L) where
  op := {
    toFun f := μ.run n fun r => f (dest r x)
    map_add' _ _ := by simp only [Pi.add_apply,Avg.add]
    map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,Avg.scale,RingHom.id_apply] }
  increasing h := (μ.run n).mono (fun r => h _)
  normalized c := (μ.run n).const c

theorem stroll (μ : Mesh L) (n : ℕ) (x : Site L) (f : Site L → ℝ) :
    walk μ n x f = μ.run n (fun r => f (dest r x)) := rfl

@[simp] theorem origin (μ : Mesh L) (x : Site L) (f : Site L → ℝ) :
    walk μ 0 x f = f x := by rw [stroll,Mesh.run_zero];rfl

theorem stroll_add (μ : Mesh L) (n m : ℕ) (x : Site L) (f : Site L → ℝ) :
    walk μ (n+m) x f = walk μ n x (fun y => walk μ m y f) := by
  simp only [stroll,Mesh.join,dest_join,Equiv.Perm.mul_apply]

theorem step (μ : Mesh L) (x : Site L) (f : Site L → ℝ) :
    walk μ 1 x f = μ.atom (fun c => f (Gas.swap c x)) := by
  rw [stroll,Mesh.front];simp [dest]

theorem move (μ : Mesh L) (x : Site L) (f : Site L → ℝ) :
    walk μ 1 x f = (1-6*μ.d)*f x + μ.d*∑ v ∈ dirs, f (x+reduce L v) := by
  have he := μ.jump x (fun v => f (x+reduce L v))
  simp only [to_dest μ.wide,Bloch.reduce_zero,add_zero,sum_sub_distrib,sum_const,Cubic.dirs_card,
    nsmul_eq_mul,Nat.cast_ofNat] at he
  rw [step,he];ring

theorem translate (μ : Mesh L) (n : ℕ) (x y : Site L) (f : Site L → ℝ) :
    walk μ n (x+y) f = walk μ n x (fun u => f (u+y)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_comm,stroll_add,stroll_add μ 1 n x,move,move]
    simp only [add_right_comm x y,ih]

theorem preserve (μ : Mesh L) (n : ℕ) (f : Site L → ℝ) :
    ∑ x, walk μ n x f = ∑ x, f x := by
  simp only [stroll,← Avg.sum,Equiv.sum_comp,Avg.const]

theorem one_zero (x y : Site L) : Ledger.one (x = y) = if x = y then 1 else 0 := by
  unfold Ledger.one;split_ifs <;> rfl

def P (μ : Mesh L) (n : ℕ) : M (Site L) := of fun i j => walk μ n i fun t => Ledger.one (t = j)

theorem act (μ : Mesh L) (n : ℕ) (x : Site L) (f : Site L → ℝ) :
    ∑ y, P μ n x y * f y = walk μ n x f := by
  simp only [P,Matrix.of_apply,← Avg.mul,← Avg.sum]
  simp [one_zero]

end Dyson.Flat
