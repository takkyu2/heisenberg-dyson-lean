module
public import Dyson.Truncate.Fourth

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

theorem truncate {α : Type} (ν : Avg α) (F : α → ℝ) (t : ℝ)
    (ht : ν (fun a => Ledger.one (t < |F a|)) ≤ C) (hv : ν (fun a => F a^2) ≤ K) :
    ν (fun a => |F a-cut t (F a)|) ≤ √C*√K := by
  have hc : ν (fun a => Ledger.one (t < |F a|)^2) ≤ C := by
    apply le_trans _ ht;apply Avg.mono;intro a;unfold Ledger.one;split <;> norm_num
  have hd : ν (fun a => |F a|^2) ≤ K := by simpa using hv
  apply le_trans _ (Shelves.schwarz _ _ _ hc hd)
  apply Avg.mono;intro a
  by_cases ha : |F a| ≤ t
  · simp [cut,Ledger.one,ha,not_lt.mpr ha]
  simp [cut,Ledger.one,ha,lt_of_not_ge ha]

theorem free_second (μ : Mesh L) (ht : n*μ.d ≤ s) (x : Site L) :
    μ.run n (fun r => fee μ x r^2) ≤ cost4 s := by
  have ha := free_fourth μ ht x
  apply le_trans (b:=μ.run n fun r => 10^6*(1+s^4+(jumps x r)^4))
  · apply Mesh.compare;intro r hr
    exact (single_bound (μ:=μ) (r:=r) (by rwa [duration,hr]) x x).1
  rw [Avg.scale,Avg.add,Avg.const];unfold cost4;gcongr

theorem on_paint (hm : Slow μ) (hh : 0 ≤ h) (ht : n*μ.d ≤ s) (m : ℕ) (x : Site L) :
    paintLaw μ n h (fun r => fee μ x (r.take m)^2) ≤ cost4 s := by
  have ha := prefix_fourth hm hh ht m x
  apply le_trans (b:=paintLaw μ n h fun r => 10^6*(1+s^4+(jumps x (r.take m))^4))
  · apply compare;intro r hr
    have hd : duration μ (r.take m) ≤ s := by
      rw [duration,List.length_take,hr]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) μ.nn).trans ht
    exact (single_bound hd x x).1
  rw [Avg.scale,Avg.add,Avg.const];unfold cost4;gcongr

open Influx Information Stride

def less (μ : Mesh L) (s : ℝ) : Family L := fun i r => cut (cap s) (fee μ i r)

theorem pay_clip {g : Grid L s} (hc : Clean g hh C) (hf : Fine g.p s) :
    |payback g hh (fee g.p) - payback g hh (less g.p s)| ≤ √(riskAt s)*√(cost4 s) := by
  apply (Avg.difference ..).trans
  change pick L (fun i => g.lot hh _) ≤ _
  apply Avg.le;intro i
  have ha := truncate _ _ _ (tilted hc hf i)
    (on_paint hc.slow hh g.length.le g.n i)
  apply le_trans _ ((forget_lot g hh _).trans_le ha)
  apply Avg.mono;intro a
  simp only [Information.half,less,Information.mark,Entry.before,Labels.seen,Ledger.one]
  split <;> simp

theorem pair_clip {g : Grid L s} (hh : 0 ≤ h) (hf : Fine g.p s) (hs : 2 ≤ s) :
    |paired g h (fee g.p) - paired g h (less g.p s)| ≤ capacity s * (√(chance s)*√(cost4 s)) := by
  apply (Avg.difference ..).trans
  change pick L (fun i => g.p.run g.n _) ≤ _
  apply Avg.le;intro i
  have ht : g.n*g.p.d ≤ s := by rw [g.dur];linarith
  have ha := truncate _ _ _ (hf.cap ht i) (free_second g.p ht i)
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (capacity_pos g.time).le)
  rw [← Avg.scale];apply Avg.mono;intro r
  simp only [Information.plain,less,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right ((reference_test hs
    ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩ _).size i r) (abs_nonneg _)

end Dyson.Truncate
