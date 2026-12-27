module
public import Dyson.Puncture.Trace

@[expose] public section
noncomputable section
namespace Dyson.Puncture
open Finset Filter Topology Matrix Dyson.Core
open Dyson.Core.Network Dyson.Core.Exposure Dyson.Core.Pass Dyson.Core.Ports Dyson.Core.Geometry
open Dyson.Core.Sweeps Dyson.Core.Sweeps.Circuit Dyson.Core.Dilute
open scoped Classical

set_option linter.unusedSectionVars false
variable {L r n m N j k K T U i : ℕ} [NeZero L] {t z p s A δ : ℝ}
variable {B P D : Finset (Site L)} {e : Edge L} {l : List (Edge L)}
variable {d : Circuit L}
open Dyson.Core.HalfPlane
open scoped Matrix.Norms.Operator
open Dyson.Core.Quantum Dyson.Core.FreeEnergy NormedSpace
variable {h : ℝ} {x y : Site L}

def pin (P : Finset (Site L)) : Op (Site L) :=
  diagonal fun σ => if Disjoint P (down σ) then (1:ℂ) else 0

def state (D : Finset (Site L)) (s h : ℝ) := pin D * exp (action D s h)

def gain (L : ℕ) [NeZero L] (s h : ℝ) :=
  Real.exp (h*(L:ℝ)^3/2) / vacuum (Edge L) s

theorem gain_pos (L : ℕ) [NeZero L] (s h : ℝ) : 0 < gain L s h :=
  div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem formula (D : Finset (Site L)) (hs : 0 ≤ s) (h : ℝ) (P : Finset (Site L)) :
    FreeEnergy.size (pin P * exp (action D s h)) = gain L s h * Z D s h P := by
  have hmul (x : ℝ) (y : ℂ) : ((x:ℂ)*y).re = x*y.re := by simp
  have he := congrArg Complex.re (matrix_perms D hs (pin P * field (Site L) (h:ℂ)))
  rw [mul_assoc,← exp_action,hmul] at he
  rw [FreeEnergy.size,← mul_right_inj' (show vacuum (Edge L) s ≠ 0 from (Real.exp_pos _).ne'),
    ← he,gain,← mul_assoc,mul_div_cancel₀ _ (show vacuum (Edge L) s ≠ 0 from (Real.exp_pos _).ne'),Z,soft_spin]
  simp only [Disk.functional,LinearMap.coe_mk,AddHom.coe_mk,seamTrace_eq,seamTrace,
    zero_mul,Complex.exp_zero,mul_one,Finset.mul_sum,Complex.re_sum,hmul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul,mul_ite,Finset.mul_sum,mul_zero]
  by_cases hp : Disjoint P (down σ)
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun π _ => ?_
    by_cases hm : paint (plain π) σ = σ
    · simp only [pin,field,hm,diagonal_mul,diagonal_apply_eq,hp,ite_true,one_mul,
        ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re]
      rw [mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,mag_down,volume,Nat.cast_pow]
      congr 3
      ring
    · simp [pin,field,hm,Ne.symm hm]
  · simp [pin,hp,diagonal_mul]

theorem pin_empty (L : ℕ) [NeZero L] : pin (∅ : Finset (Site L)) = 1 := by simp [pin]

theorem action_empty (L : ℕ) [NeZero L] (s h : ℝ) :
    action (∅ : Finset (Site L)) s h = torusOp L s h := by
  have he : finish (∅ : Finset (Site L)) = tip := by funext e; simp [finish,usable]
  rw [action,he]; rfl

theorem tr_balance (D : Finset (Site L)) (hs : 0 ≤ s) (h : ℝ) :
    trExp (action D s h) = gain L s h * Z D s h ∅ := by
  rw [← formula D hs,pin_empty,one_mul,FreeEnergy.size,← trExp_trace (action_self _ _ _),
    Complex.ofReal_re]

theorem fixed (D : Finset (Site L)) (e : Edge L) (x) (hx : x ∈ D) :
    Equiv.swap e.1 (finish D e) x = x := by
  rw [finish]
  split
  next he =>
    have hh : Disjoint D {e.1,tip e} := of_decide_eq_true he
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => disjoint_left.mp hh hx (by rw [h];simp))
      (fun h => disjoint_left.mp hh hx (by rw [h];simp))
  next => simp

end Dyson.Puncture
