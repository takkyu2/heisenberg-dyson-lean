module
public import Dyson.Palm.Colour

@[expose] public section
noncomputable section
namespace Dyson.Palm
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

open Core.Revelation

theorem identity (h : ℝ) (r : Story L) (S : Finset (Site L)) :
    duet (roll r) (exp (-h)) 0 (fun _ D => contains S D) = color h r (contains S) := by
  rw [marginal]
  simp only [domain,sum_filter,color]
  apply sum_congr rfl;intro B _
  change (if travel B r = B then _ else _) = _
  unfold Ledger.one;split_ifs <;> simp_all only [mul_one,mul_zero]

theorem upper (hh : 0 ≤ h) (r : Story L) (S : Finset (Site L)) :
    Screen.density h r * Labels.draw h (dest r) (contains S) ≤
      2^S.card * color h r (contains S) := by
  rw [Screen.density,← roll_perm,Labels.product h (roll r),← identity]
  exact duet_bound _ _ (Labels.range hh)

theorem lower (hh : 0 ≤ h) (r : Story L) (S : Finset (Site L)) :
    color h r (contains S) ≤ Screen.density h r * Labels.draw h (dest r) (contains S) := by
  rw [Screen.density,← roll_perm,Labels.product h (roll r),← identity]
  apply duet_mono _ (Labels.range hh)
  intro B _ D hD
  have he : D ⊆ B := (mem_filter.mp hD).2
  change contains S D ≤ contains S B
  by_cases ht : S ⊆ D
  · simp [contains,Ledger.one,ht,ht.trans he]
  rw [contains,Ledger.one,ite_eq_right ht];exact one_nn _

theorem move (a : Edge L) (B S : Finset (Site L)) :
    contains (send S (some a)) (send B (some a)) = contains S B := by
  have he : send S (some a) ⊆ send B (some a) ↔ S ⊆ B := by
    simpa only [travel_front,travel_nil] using
      (travel_subset (B:=S) (D:=B) [some a])
  unfold contains;rw [he]

theorem insert_edge (hμ : Slow μ) (n : ℕ) (h : ℝ) (a : Edge L) (S : Finset (Site L)) :
    μ.run (n+(n+1)) (fun r => color h (some a::r) (contains S)) ≤
      μ.run ((n+1)+(n+1)) (fun r => color h r (contains (send S (some a)))) +
      μ.run ((n+1)+(n+1)) (fun r => color h r (contains S)) := by
  simp only [color,travel_front,Avg.sum,Avg.scale,trace_step]
  conv => rhs;lhs;rw [← Equiv.sum_comp (carry [some a])]
  rw [← sum_add_distrib]
  apply sum_le_sum;intro B _
  simp only [carry,Equiv.coe_fn_mk,travel_front,travel_nil,move,send_card]
  exact (mul_le_mul_of_nonneg_left (cross_bound hμ n _ _)
    (mul_nonneg (by positivity) (show 0 ≤ contains S B from one_nn _))).trans_eq (mul_add ..)

end Dyson.Palm
