module
public import Dyson.Energy.Damped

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

def changeMean (μ : Mesh L) (B : Finset (Site L)) (F : Tick L → ℝ) :=
  μ.atom (fun e => F (spare B e))-F none

theorem drift_bound (μ : Mesh L) (B : Finset (Site L)) (hf : ∀ c, |F₂ c| ≤ C) :
    |changeMean μ B F₂| ≤ μ.d*(Energy.width L*(2*C)) := by
  rw [changeMean,Mesh.expand,spare,add_sub_cancel_left,abs_mul,abs_of_nonneg μ.nn]
  apply mul_le_mul_of_nonneg_left _ μ.nn
  apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_card_nsmul _ _ (2*C)
    (fun e _ => (abs_sub ..).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm))).trans_eq
    (by rw [card_univ,nsmul_eq_mul];rfl)

theorem one_step (μ : Mesh L) (B : Finset (Site L)) (hf : ∀ c, |F₂ c| ≤ C) :
    |μ.atom (fun c => μ.atom (fun e => F₂ (repl B c e)))-μ.atom F₂| ≤
    2*Energy.width L^2*μ.d^2*C := by
  let D := changeMean μ B F₂
  have hd := drift_bound μ B hf
  have he (c) : μ.atom (fun e => F₂ (repl B c e)) =
      F₂ (seen B c) + if seen B c = none then D else 0 := by
    by_cases hc : seen B c = none
    · simp only [repl,hc,ite_true,D,changeMean];ring
    simp only [repl,ite_eq_right hc,Avg.const,add_zero]
    rw [seen_ne hc]
  have hq (c) : F₂ (seen B c) + F₂ (spare B c) = F₂ c + F₂ none := by
    cases c with
    | none => rfl
    | some e => by_cases hf : Free B e <;> simp [seen,spare,hf,add_comm]
  have hz := congrArg μ.atom.op (funext hq)
  change μ.atom (fun c => F₂ (seen B c) + F₂ (spare B c)) = μ.atom (fun c => F₂ c + F₂ none) at hz
  rw [Avg.add,Avg.add,Avg.const] at hz
  simp only [he,Avg.add]
  rw [Mesh.expand μ (fun c => if seen B c = none then D else 0)]
  have ha : μ.atom (fun c => F₂ (seen B c)) + (if seen B none = none then D else 0) = μ.atom F₂ := by
    simp only [show seen B none = none from rfl,ite_true,D,changeMean];linarith only [hz]
  rw [← add_assoc,ha,add_sub_cancel_left,abs_mul,abs_of_nonneg μ.nn]
  have hb (a : Edge L) :
      |(if seen B (some a) = none then D else 0) - (if seen B none = none then D else 0)| ≤ |D| := by
    by_cases h : seen B (some a) = none <;> simp [h,show seen B none = none from rfl]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_card_nsmul _ _ _ (fun a _ => (hb a).trans hd))) μ.nn).trans_eq
  rw [card_univ,nsmul_eq_mul,Energy.width];ring

end Dyson.Redraw
