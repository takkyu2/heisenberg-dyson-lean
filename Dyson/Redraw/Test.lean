module
public import Dyson.Redraw.Work
public import Dyson.Influx.Average

@[expose] public section
noncomputable section
namespace Dyson.Redraw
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

variable {φ : Information.Family L}

theorem seen_value (hf : Information.Observable C φ) (i : Site L) (hr : r.length = w.length) :
    φ i (Screen.update {i} r w) = φ i r := by
  rw [← hf.tracks i {i} (mem_singleton_self _) _,record_update _ hr,hf.tracks i _ (mem_singleton_self _)]

theorem refreshed_value (μ : Mesh L) (n : ℕ) (i : Site L) (hf : Information.Observable C φ) :
    resample μ n {i} (fun r => φ i r * restEnergy μ n r i) =
    μ.run n (fun r => φ i r * deviation μ {i} r) := by
  apply same;intro r hr
  rw [← refreshed μ i r hr,← Avg.scale]
  apply same;intro w hw
  simp only [seen_value hf i (hr.trans hw.symm)]

theorem idle_value (μ : Mesh L) (ht : (n:ℝ)*μ.d ≤ s) (i : Site L)
    (hf : Information.Observable C φ) :
    |μ.run n (fun r => φ i r * fee μ i r)-μ.run n (fun r => φ i r * deviation μ {i} r)| ≤
    C*(μ.d*(Energy.flatFee L s*exp (Screen.tariff L 2*(n*μ.d)))) := by
  have hc := (abs_nonneg _).trans (hf.size i [])
  have hs : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) μ.nn).trans ht
  apply (Avg.difference ..).trans
  apply le_trans (b:=μ.run n (fun r => C*(μ.d*(Energy.flatFee L s*exp (2*hits r)))))
  · apply μ.compare;intro r hr
    have hv := Energy.idle_cost (s:=s) (r:=r) (w:=[]) μ {i} (by rw [List.append_nil,duration,hr];exact ht)
    rw [List.append_nil] at hv
    rw [← mul_sub,Energy.fee,Energy.bill_eq,sub_sub_cancel,abs_mul]
    exact mul_le_mul (hf.size ..) hv (abs_nonneg _) hc
  simp only [Avg.scale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (run_exp ..) (Energy.flatFee_nn _ hs)) μ.nn) hc

def tax (μ : Mesh L) (n : ℕ) (s C : ℝ) :=
  C*(μ.d*(Energy.flatFee L s*exp (Screen.tariff L 2*(n*μ.d)))) +
  billAt μ n (C*inflation L s)

theorem substitute (μ : Mesh L) (ht : (n:ℝ)*μ.d ≤ s) (i : Site L)
    (hf : Information.Observable C φ) :
    |μ.run n (fun r => φ i r * fee μ i r)-μ.run n (fun r => φ i r * restEnergy μ n r i)| ≤
    tax μ n s C := by
  apply (abs_sub_le _ (μ.run n (fun r => φ i r * deviation μ {i} r)) _).trans
  apply add_le_add (idle_value μ ht i hf)
  rw [← refreshed_value μ n i hf]
  have hc := (abs_nonneg _).trans (hf.size i [])
  have hs : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) μ.nn).trans ht
  apply chain _ _ _ (mul_nonneg hc (inflation_pos _ hs).le)
  intro r
  rw [abs_mul,mul_assoc];exact mul_le_mul (hf.size ..) (Redraw.price μ n i ht r)
    (abs_nonneg _) hc

end Dyson.Redraw
