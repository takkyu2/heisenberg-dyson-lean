module
public import Dyson.Core.Escape.Loss

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}

def risk (s : ℝ) (m : ℕ) := 2+3*speed s m

theorem risk_pos (s : ℝ) (m : ℕ) : 0 < risk s m := by
  have := speed_pos s m;unfold risk;positivity

theorem lost (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (hj : 0 < j) (hr : 0 < R)
    (h : ∀ᶠ M in together hs, M.pool (bad m k N τ) < 1/(j:ℝ)^4) :
    ∀ᶠ M in together hs, Traverse.law M (R^2) (loss m k N τ (j^2*R)) ≤ risk s m / (j:ℝ)^4 := by
  filter_upwards [h,far hs hc hw H (R^2) (j^2*R)] with M hm ht
  unfold loss
  rw [Avg.add,Avg.add,at_start,at_end,risk,add_div]
  refine add_le_add ((add_le_add hm.le hm.le).trans_eq (by rw [← add_div];norm_num)) ?_
  rw [le_div_iff₀ (by positivity)]
  push_cast at ht
  apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
  linarith only [ht]

def tail (s : ℝ) (m : ℕ) (C : ℝ) := 2*(4*C^4 + risk s m)

theorem tail_pos (s : ℝ) (m : ℕ) (C : ℝ) : 0 < tail s m C := by
  have := risk_pos s m;unfold tail;positivity

theorem estimate (hS : Fair S) (hC : Bound S C) (hB : Soft B)
    (hb : Covers m k N τ B) (hj : 0 < j) (hr : 0 < R)
    (ht : Traverse.law M (R^2) (loss m k N τ (j^2*R)) ≤ risk s m / (j:ℝ)^4) :
    Traverse.law M (R^2) (fun x => (Probe.read (restrict (profit S (R^2))) x -
      Probe.read (trim B (j*R:ℝ) (j^2*R) (profit S (R^2))) x)^2) ≤
      tail s m C * (R:ℝ)^2 / (j:ℝ)^2 := by
  apply ((Traverse.law M (R^2)).mono
    (trim_square hB hb (by positivity : 0 < (j:ℝ)*R) (j^2*R) (profit S (R^2)))).trans
  rw [Avg.scale,Avg.add,Avg.div,Avg.scale]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right (hS.fourth hC _ M) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _))) (by norm_num))
  apply le_of_eq;unfold tail;push_cast;field_simp

end Dyson.Core.Escape
