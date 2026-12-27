module
public import Dyson.Puncture.Ratio
public import Dyson.Screen.Response
public import Dyson.Core.FreeEnergy.Holder

@[expose] public section
noncomputable section
namespace Dyson.Tracks
open Finset Filter Topology Dyson.Core Dyson.Core.Pointed Dyson.Gas Dyson.Screen Matrix
open Dyson.Core.Quantum Dyson.Core.FreeEnergy.Reflect
open Dyson.Puncture
open scoped Matrix.Norms.Operator
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {A U : Op (Site L)} {z : ℝ}

def skew (B : Finset (Site L)) : Op (Site L) :=
  ∑ e : Edge L, (pair e.1 (finish B e) - 1)

def wait (B : Finset (Site L)) (d : ℝ) : Op (Site L) :=
  1 + (d/(1-(contacts B).card*d)) • skew B

def gate (μ : Mesh L) (B : Finset (Site L)) : Tick L → Op (Site L)
  | none => wait B μ.d
  | some e => pair e.1 (tip e)

def unitOp (c : Tick L) := transport 0 (atTick c)
@[simp] theorem unit_none : unitOp (none : Tick L) = 1 := transport_idle 0
@[simp] theorem unit_some (e : Edge L) : unitOp (some e) = pair e.1 (tip e) :=
  (pair_bond L e).symm

theorem eq_free (B : Finset (Site L)) (e : Edge L) :
    usable B e = true ↔ Free B e := by simp [usable,Free]

theorem reserve (μ : Mesh L) (hb : B.card ≤ 2) : 0 < 1- (contacts B).card * μ.d := by
  have ht : ((contacts B).card:ℝ) ≤ 12 := by
    exact_mod_cast (contacts_card B).trans (by omega : 6*B.card ≤ 12)
  linarith [μ.hs,mul_le_mul_of_nonneg_right ht μ.nn]

theorem amount (μ : Mesh L) (hb : B.card ≤ 2)
    (f : Tick L → (Op (Site L) →ₗ[ℝ] ℝ)) :
    μ.atom (fun c => f (seen B c) (unitOp c)) =
    μ.atom (fun c => f (seen B c) (gate μ B (seen B c))) := by
  have he (e : Edge L) :
      f (seen B (some e)) (unitOp (some e)) - f (seen B (some e)) (gate μ B (seen B (some e))) =
        f none (pair e.1 (finish B e)-1) +
          (f none 1 - f none (wait B μ.d)) -
          (if e ∈ contacts B then (f none 1 - f none (wait B μ.d)) else 0) := by
    by_cases h : Free B e
    · simp [seen,h,gate,contacts,finish,(eq_free B e).mpr h]
    · simp [seen,h,gate,contacts,finish,mt (eq_free B e).mp h,same_pair]
  rw [← sub_eq_zero,← Avg.sub,Mesh.expand]
  simp only [he]
  simp only [seen,gate,unit_none,sub_right_comm (_+_) (ite _ _ _),add_sub_cancel_right]
  rw [sum_sub_distrib]
  rw [← sum_filter,show univ.filter (fun e => e ∈ contacts B) = contacts B by ext; simp,
    sum_const,nsmul_eq_mul]
  unfold wait skew
  simp only [map_add,map_smul,smul_eq_mul,map_sum]
  have hu := (reserve μ hb).ne'
  apply mul_left_cancel₀ hu
  rw [mul_zero]
  field_simp [hu]
  ring

def stack (μ : Mesh L) : Finset (Site L) → Story L → List (Op (Site L))
  | _,[] => []
  | B,c::r => stack μ (send B c) r ++ [gate μ B c]

theorem send_size (B : Finset (Site L)) (c : Tick L) : (send B c).card = B.card :=
  card_image_of_injective _ (Gas.swap c).injective

theorem stack_len (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    (stack μ B r).length = r.length := by
  induction r generalizing B <;> simp [stack, *]

end Dyson.Tracks
