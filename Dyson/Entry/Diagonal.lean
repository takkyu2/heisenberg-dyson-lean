module
public import Dyson.Screen.Response

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

open Quantum Angular Pin

theorem twice_up [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) (z : ℝ) (x : α) :
    2*Pin.C τ z x x = (trace (W τ z)).re + chargeAt τ z x := by
  have hm : raise * Angular.lower + raise * Angular.lower = 1 + pauliZ := by
    ext i j; cases i <;> cases j <;> norm_num [Matrix.mul_apply,raise,Angular.lower,pauliZ,
      Matrix.one_apply,charge,diagonal_apply]
  rw [two_mul,Pin.C,← Complex.add_re,← trace_add,← Matrix.add_mul,← map_mul,← map_add,hm,
    map_add,map_one,Matrix.add_mul,one_mul,trace_add,Complex.add_re,chargeAt]

def visit (z : ℝ) (U : M (Site L)) (x : Site L) := (1-z • U)⁻¹ x x - 1

theorem raw_inverse (hz : z ∈ Set.Ico (0:ℝ) 1) (B : Finset (Site L)) (r : Story L)
    (x : Site L) : res B z (Network.route (dest r)) x x =
      (visit z (kernel (raw (roll r) B)) x+1) * Labels.mobile x B := by
  have hh : Submarkov (Network.route (dest r)) := by
    rw [← Exposure.arrow_move];exact (Exposure.arrow_routing _).submarkov
  have hp := Arc.push (X:=raw (roll r) B) hz hh (raw_kernel ..)
  rw [← hp,Pin.blind_right,disc,visit,sub_add_cancel]
  simp [Labels.mobile,Ledger.one]

theorem diagonal (hz : z ∈ Set.Ico (0:ℝ) 1) (r : Story L) (x : Site L) :
    ∑ B, Screen.ticket z B r * Labels.seen x B =
    2*∑ B, Screen.ticket z B r * (Labels.mobile x B * visit z (kernel (raw (roll r) B)) x) := by
  have hu := twice_up (dest r) z x
  have hb := blind_part (dest r) z x x
  rw [ite_eq_left rfl] at hb
  rw [C_eq _ hz,pointed,trace_W,Complex.ofReal_re,← total_part,← hb] at hu
  have ha (B : Finset (Site L)) : blind B x x = Labels.mobile x B := by
    rw [blind_eq,diagonal_apply_eq];simp [Labels.mobile,Ledger.one]
  simp only [ha,raw_inverse hz] at hu
  have hs (B : Finset (Site L)) : Labels.seen x B = 1-Labels.mobile x B := by
    rw [Labels.complements];ring
  have hf (B : Finset (Site L)) :
      part z (Exposure.move (dest r)) B *
        ((visit z (kernel (raw (roll r) B)) x+1)*Labels.mobile x B) =
      part z (Exposure.move (dest r)) B *
        (Labels.mobile x B * visit z (kernel (raw (roll r) B)) x) +
        part z (Exposure.move (dest r)) B * Labels.mobile x B := by ring
  simp only [hf,sum_add_distrib] at hu
  simp only [Screen.ticket,hs,mul_sub,mul_one,sum_sub_distrib]
  linarith

end Dyson.Entry
