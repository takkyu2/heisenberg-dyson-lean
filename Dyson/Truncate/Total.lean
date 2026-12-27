module
public import Dyson.Redraw.Pair

@[expose] public section
noncomputable section
namespace Dyson.Truncate
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
open Dyson.Energy (signal leg net strokeAt budget driftNet expense)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}
variable {K' : ℝ}

open Channel (course_pos column_sum)

theorem mass (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    ∑ i, |wind μ B r i| ≤ 2*tally μ B r := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r c ih =>
    rw [Cuts.tally_join,Cuts.tally_one,mul_add,Drag.wind_join]
    apply (sum_le_sum (s:=univ) (fun i _ => abs_add_le (wind μ B r i)
      ((course μ B r *ᵥ wind μ (travel B r) [c]) i))).trans
    rw [sum_add_distrib];apply add_le_add ih
    simp only [mulVec,dotProduct]
    apply (sum_le_sum fun i _ => abs_sum_le_sum_abs
      (fun j => course μ B r i j*wind μ (travel B r) [c] j) univ).trans
    rw [sum_comm]
    simp only [abs_mul,abs_of_nonneg (course_pos ..),← Finset.sum_mul,column_sum,one_mul]
    exact (sum_le_sum fun _ _ => Drag.wind_bound ..).trans (Channel.source_mass ..)

theorem point (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    |wind μ B r i| ≤ 2*tally μ B r :=
  (single_le_sum (f:=fun i => |wind μ B r i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (mass ..)

def ceiling (K : ℝ) := 2+4*K
theorem ceiling_nn (hk : 0 ≤ K) : 0 ≤ ceiling K := by unfold ceiling;positivity

theorem leg_bound (hk : ∀ i, |wind μ B r i| ≤ K) (e : Edge L) :
    |leg μ B r e| ≤ ceiling K := by
  obtain ⟨ha,hb⟩ := Shell.term_range (axis_abs e) (hk e.1)
  obtain ⟨hc,hd⟩ := Shell.term_range (show |-Shell.axis e| ≤ 1 by rw [abs_neg];exact axis_abs e)
    (hk (tip e))
  rw [leg,abs_le,ceiling];constructor <;> linarith

theorem street (hk : ∀ i, |wind μ B r i| ≤ K)
    (c : Tick L) (n : ℕ) (hn : 0 < n) :
    |strokeAt (signal μ B r) c|^n ≤ occ c B * ceiling K^n := by
  have hp : 0 ≤ ceiling K := ceiling_nn ((abs_nonneg _).trans (hk 0))
  cases c with
  | none => simp [strokeAt,occ,zero_pow hn.ne']
  | some a =>
    rw [strokeAt,signal];split
    · rw [abs_zero,zero_pow hn.ne'];exact mul_nonneg (occ_nn ..) (by positivity)
    next he =>
      have hx : 1 ≤ occ (some a) B := by
        by_cases hi : a.1 ∈ B
        · simp [occ,Labels.seen,Ledger.one,hi];split <;> norm_num
        have hh : tip a ∈ B := by by_contra h;exact he ⟨hi,h⟩
        simp [occ,Labels.seen,Ledger.one,hi,hh]
      exact (pow_le_pow_left₀ (abs_nonneg _) (leg_bound hk a) n).trans
        (le_mul_of_one_le_left (by positivity) hx)

end Dyson.Truncate
