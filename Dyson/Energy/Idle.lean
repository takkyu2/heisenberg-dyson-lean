module
public import Dyson.Energy.Gains

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

def width (L : ℕ) [NeZero L] := (Fintype.card (Edge L):ℝ)

theorem width_nn (L : ℕ) [NeZero L] : 0 ≤ width L := Nat.cast_nonneg _

theorem global_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    |wind μ B r x| ≤ hits r + duration μ r*width L := by
  rw [Drag.wind_eq];split
  · rw [abs_zero];exact add_nonneg (hits_nn _) (mul_nonneg (duration_nn ..) (width_nn _))
  apply (Avg.abs_le ..).trans
  apply ((μ.run _).mono (fun w => (hit_bound (Screen.update B r w) x).trans
    (hits_update B r w))).trans_eq
  rw [Avg.add,Avg.const,Tracks.mean_hits,duration,width,mul_assoc]

theorem leg_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (e : Edge L) :
    |leg μ B r e| ≤ 2+4*(hits r+duration μ r*width L) := by
  obtain ⟨ha,hb⟩ := Shell.term_range (axis_abs e) (global_bound μ B r e.1)
  obtain ⟨hc,hd⟩ := Shell.term_range (show |-Shell.axis e| ≤ 1 by rw [abs_neg];exact axis_abs e)
    (global_bound μ B r (tip e))
  rw [leg,abs_le];constructor <;> linarith

def intensity (μ : Mesh L) (r : Story L) :=
  μ.d*(width L*(2+4*(hits r+duration μ r*width L)))

theorem intensity_nn (μ : Mesh L) (r : Story L) : 0 ≤ intensity μ r := by
  have := μ.nn;have := width_nn L;have := hits_nn r;have := duration_nn μ r
  unfold intensity;positivity

theorem idle_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (c : Tick L) :
    |idleLoss μ B r c| ≤ intensity μ r * Screen.bill c := by
  cases c with
  | none => simp [idleLoss,seen,Screen.bill]
  | some a =>
    rw [Screen.bill,mul_one,idleLoss];split
    · rw [abs_zero];exact intensity_nn ..
    rw [abs_mul,abs_of_nonneg μ.nn]
    apply mul_le_mul_of_nonneg_left _ μ.nn
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b:=∑ _ : Edge L, (2+4*(hits r+duration μ r*width L)))
    · apply sum_le_sum;intro e _;split
      · exact leg_bound ..
      rw [abs_zero];exact (abs_nonneg _).trans (leg_bound μ B r e)
    rw [sum_const,card_univ,nsmul_eq_mul];exact le_rfl

theorem serial_hits (r : Story L) : cuts r (fun _ c _ => Screen.bill c) = hits r := by
  induction r <;> simp_all [cuts,Screen.hits]

theorem idle_le (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    |erasure μ B r| ≤ intensity μ r*hits r := by
  conv => rhs;arg 2;rw [← serial_hits]
  rw [← Cuts.scale]
  apply Cuts.bound;intro a c b he
  apply (idle_bound ..).trans
  apply mul_le_mul_of_nonneg_right _ (Distant.bill_nn _)
  rw [he,intensity,intensity,reflect_hits,duration_reverse,hits_join,duration_join]
  have := μ.nn;have := width_nn L;have := hits_nn (c::b);have := duration_nn μ (c::b)
  gcongr <;> linarith

def flatFee (L : ℕ) [NeZero L] (s : ℝ) := width L*(6+4*s*width L)

theorem flatFee_nn (L : ℕ) [NeZero L] (hs : 0 ≤ s) : 0 ≤ flatFee L s := by
  have := width_nn L;unfold flatFee;positivity

theorem idle_cost (μ : Mesh L) (B : Finset (Site L)) (hw : duration μ (r++w) ≤ s) :
    |erasure μ B r| ≤ μ.d*(flatFee L s*exp (2*hits (r++w))) := by
  apply (idle_le μ B r).trans
  have hx : hits r ≤ exp (hits (r++w)) := by
    linarith only [le_add_of_nonneg_right (a:=hits r) (hits_nn w),hits_join r w,
      add_one_le_exp (hits (r++w))]
  have he : hits r ≤ exp (2*hits (r++w)) := hx.trans
    (exp_le_exp.mpr (by linarith only [hits_nn (r++w)]))
  have hh : hits r*hits r ≤ exp (2*hits (r++w)) := by
    rw [two_mul,exp_add];exact mul_self_le_mul_self (hits_nn _) hx
  have hd := duration_nn μ r
  rw [duration_join] at hw
  have hv : duration μ r * hits r ≤ s*exp (2*hits (r++w)) := mul_le_mul
    (by linarith only [hw,duration_nn μ w]) he (hits_nn _) (by linarith [duration_nn μ w])
  unfold intensity flatFee
  rw [mul_assoc,mul_assoc (width L),mul_assoc (width L)]
  apply mul_le_mul_of_nonneg_left _ μ.nn
  apply mul_le_mul_of_nonneg_left _ (width_nn L)
  linarith only [he,hh,mul_le_mul_of_nonneg_right hv (width_nn L)]

end Dyson.Energy
