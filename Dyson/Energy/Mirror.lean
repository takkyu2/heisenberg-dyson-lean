module
public import Dyson.Shell.Pair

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

theorem repl_back (B : Finset (Site L)) (c a : Tick L) : repl (send B c) c a = repl B c a := by
  cases c with
  | none => simp
  | some e =>
    by_cases hf : Free B e
    · rw [hf.send_eq]
    have hm : ¬ Free (send B (some e)) e := by
      intro h
      apply hf
      constructor
      · intro hi
        have hj := mem_send (c:=some e) |>.mpr hi
        apply h.2;simpa [Gas.swap] using hj
      intro hi
      have hj := mem_send (c:=some e) |>.mpr hi
      apply h.1;simpa [Gas.swap] using hj
    simp [repl,seen,hf,hm]

theorem send_back (B : Finset (Site L)) (c : Tick L) : send (send B c) c = B := by
  simpa only [List.reverse_singleton,travel_front,travel_nil] using travel_back B [c]

theorem mirrored (B : Finset (Site L)) (he : r.length = w.length) :
    Screen.update (travel B r) r.reverse w.reverse = (Screen.update B r w).reverse := by
  induction r generalizing w B with
  | nil => simp [Screen.update]
  | cons c r ih =>
    cases w with
    | nil => simp at he
    | cons e w =>
      simp only [List.length_cons,Nat.succ.injEq] at he
      rw [travel_front,List.reverse_cons,List.reverse_cons,
        update_join _ (by simp [he]),travel_back,ih _ he]
      simp only [Screen.update,List.reverse_cons,repl_back]

theorem rear_raw (r : Story L) (B : Finset (Site L)) (x : Site L) :
    rear (raw (roll r) B) x = -Arc.step (roll r.reverse) (travel B r) x := by
  obtain ⟨i,rfl⟩ := (dest r).surjective x
  rw [raw_rear,Function.comp_apply,roll_perm,Equiv.symm_apply_apply]
  simp [Arc.step,Arc.d,roll,disp_reverse];split <;> simp

theorem rear_back (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    rear (sheet μ B r) = -wind μ (travel B r) r.reverse := by
  funext i
  change μ.run r.length (fun w => rear (raw (roll (Screen.update B r w)) B) i) =
    -(μ.run r.reverse.length (fun w => Arc.step (roll (Screen.update (travel B r) r.reverse w))
      (travel B r) i))
  rw [List.length_reverse,← Mesh.reverse μ _ (fun w => Arc.step _ _ i),← Avg.neg]
  apply same;intro w hw
  rw [rear_raw,mirrored _ hw.symm,travel_update _ hw.symm]

end Dyson.Energy
