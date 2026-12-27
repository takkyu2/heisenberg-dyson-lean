module
public import Dyson.Flood.Faith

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
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}

def rate (μ : Mesh L) (B : SetL L) (c : Tick L) (a : Edge L) :=
  if seen B c = none then (if Free B a then μ.d else 0)
  else Ledger.one (c = some a)

def ends (a : Edge L) (i : Site L) := Ledger.one (a.1 = i) + Ledger.one (tip a = i)

def strike (c : Tick L) (i : Site L) := ∑ a : Edge L, Ledger.one (c = some a) * ends a i

theorem ends_nn (a : Edge L) (i : Site L) : 0 ≤ ends a i :=
  add_nonneg (Ledger.one_nn _) (Ledger.one_nn _)

theorem strike_some (a : Edge L) (i : Site L) : strike (some a) i = ends a i := by
  simp [strike,Ledger.one,ite_mul]

theorem strike_none (i : Site L) : strike none i = 0 := by simp [strike,Ledger.one]

theorem single (c : Tick L) : ∑ a : Edge L, Ledger.one (c = some a) = Screen.bill c := by
  cases c <;> simp [Ledger.one,Screen.bill]

theorem sum_ends (i : Site L) : ∑ a : Edge L, ends a i = 6 := by
  rw [show ends = fun (a : Edge L) i => Ledger.one (a.1 = i) + Ledger.one (tip a = i)
    from rfl,count_edges (fun x => Ledger.one (x=i))]
  simp [Flat.one_zero]

theorem rate_nn (μ : Mesh L) (B : SetL L) (c : Tick L) (a : Edge L) :
    0 ≤ rate μ B c a := by unfold rate;split_ifs;exact μ.nn;exact le_rfl;exact Ledger.one_nn _

theorem rate_act (μ : Mesh L) (B : SetL L) (c : Tick L) (i : Site L) (f : Site L → ℝ) :
    ∑ j, gate μ B c i j * f j = f i + ∑ a : Edge L, rate μ B c a *
      (f (Gas.swap (some a) i) - f i) := by
  rw [gate_eval]
  by_cases he : seen B c = none
  · simp only [repl,rate,he,ite_true,Mesh.expand,spare,Gas.swap,Equiv.Perm.one_apply,
      Finset.mul_sum]
    congr 1;apply sum_congr rfl;intro a _
    by_cases ha : Free B a <;> simp [ha]
  cases c with
  | none => exact False.elim (he rfl)
  | some a => simp [repl,rate,he,Ledger.one,ite_mul]

theorem empty_rate (μ : Mesh L) (c : Tick L) (a : Edge L) :
    rate μ ∅ c a = μ.d := by cases c <;> simp [rate,seen,Free]

theorem empty_gate (μ : Mesh L) (c : Tick L) : gate μ ∅ c = P μ 1 := by
  have he (a : Tick L) : repl ∅ c a = a := by cases c <;> cases a <;> simp [repl,spare,seen,Free]
  ext i j
  simp only [gate,P,Matrix.of_apply,he,Flat.step]

end Dyson.Flood
