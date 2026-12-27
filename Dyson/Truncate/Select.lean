module
public import Dyson.Truncate.Limit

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

theorem nest (hd : D ⊆ B) (r : Story L) : record D (record B r) = record D r := by
  induction r generalizing B D with
  | nil => rfl
  | cons c r ih =>
    have ha : send D c ⊆ send B c := image_mono _ hd
    simp only [record]
    cases c with
    | none => rw [seen,ih ha]
    | some a =>
      by_cases hb : Free B a
      · have he : Free D a := ⟨fun h => hb.1 (hd h),fun h => hb.2 (hd h)⟩
        simp only [seen,hb,he,ite_true,send_nil,hb.send_eq,he.send_eq,ih hd]
      rw [seen,if_neg hb,ih ha]

theorem run_eq (μ : Mesh L) (n : ℕ) (h : ∀ r : Story L, r.length = n → F r = G r) :
    μ.run n F = μ.run n G := by
  exact le_antisymm (μ.compare n fun r hr => (h r hr).le)
    (μ.compare n fun r hr => (h r hr).ge)

theorem run_take (μ : Mesh L) (hm : m ≤ n) (F : Story L → ℝ) :
    μ.run n (fun r => F (r.take m)) = μ.run m F := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Mesh.join];apply run_eq;intro r hr
  simp only [← hr,List.take_left,Avg.const]

theorem track (hi : x ∈ B) (μ : Mesh L) (r : Story L) :
    fee μ x (record B r) = fee μ x r := by
  rw [← Energy.fee_record μ x (record B r),nest (singleton_subset_iff.mpr hi),Energy.fee_record]

def cut (t a : ℝ) := if |a| ≤ t then a else 0

theorem cut_abs (ht : 0 ≤ t) (a : ℝ) : |cut t a| ≤ t := by
  unfold cut;split
  · assumption
  simpa using ht

theorem cut_le (t a : ℝ) : |cut t a| ≤ |a| := by
  unfold cut;split
  · exact le_rfl
  simp

theorem visible (μ : Mesh L) (hs : 0 ≤ s) :
    Information.Observable (cap s) (fun i r => cut (cap s) (fee μ i r)) := by
  refine ⟨fun i r => cut_abs (cap_pos hs) _,?_⟩
  intro i B hi r;rw [track hi]

def riskAt (s : ℝ) := Tracks.fee*chance s+dust s
theorem riskAt_fast : Fast riskAt := (chance_fast.const _).sum dust_fast

theorem tilted {g : Grid L s} (hc : Clean g hh C) (hf : Fine g.p s) (x : Site L) :
    paintLaw g.p (g.n+g.n) h (fun r => Ledger.one (cap s < |fee g.p x (r.take g.n)|))
      ≤ riskAt s := by
  apply le_trans (Visit.tilted hc.law {x} (by simp)
    (fun r => cap s < |fee g.p x (r.take g.n)|) ?_)
  · rw [run_take g.p (Nat.le_add_right g.n g.n) (fun r => Ledger.one (cap s < |fee g.p x r|))]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (hf.cap (n:=g.n) (by rw [g.dur];linarith [g.time]) x) Tracks.fee_pos.le) _
  intro r
  change cap s < |fee g.p x (Entry.before g.n (record {x} r))| ↔ _
  rw [Information.record_take,Energy.fee_record];rfl

end Dyson.Truncate
