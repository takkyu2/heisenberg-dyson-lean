module
public import Dyson.Crossing.Near

@[expose] public section
noncomputable section
namespace Dyson.Crossing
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
open Dyson.Cubic (mode Wave mean mean_sub mean_const mode_zero intCube mode_abs mean_scale)
open Dyson.Collision (spec_nn mean_abs spectral_mono dampStep alpha discount smoothing)
open Dyson.Thermal (heat spectral)
open Dyson.Influx
open Dyson.Information (pick pick_exchange pick_eq Observable Family prior)
open Dyson.Stride (payback Close)
open Dyson.Truncate (Fine cut)
open Dyson.Pause (inner outer layer steps clipAt sideWind localSum both)
open Dyson.Shell (occupied second disks)
attribute [local irreducible] Geometry.ball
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
variable {ξ : Wave} {f₀ : Family L} {J : ℕ}
variable {m₀ : ℕ} {a₀' : Play L}

def outside (s : ℝ) (B : Finset (Site L)) (y : Site L) :=
  Shell.square s s + 2*Shell.size s^2*disks (occupied B y) (layer s) (height s)

theorem out_nn (s : ℝ) (B : Finset (Site L)) (y : Site L) :
    0 ≤ outside s B y := add_nonneg (Shell.square_nn ..)
      (mul_nonneg (by positivity) (Shell.disks_nn ..))

theorem distant (h : Under μ s r B y) (m : ℕ) (hs : ¬ occupied B y (inner s)) :
    |cross μ m y (r,B)-picture μ s y (r,B)| ≤ outside s B y := by
  have he : closeSet s B y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro x hx
    exact hs ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  have hi : ∀ k, k < layer s → ¬occupied B y (2^k) := by
    rintro k hk ⟨x,hx,hb⟩
    exact hs ⟨x,Near.mono hx (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hk.le),hb⟩
  have ha : (wind μ B (r.take m) y)^2 ≤ outside s B y :=
    Shell.sum_bound h.scope (Shell.quiet_wind (Palm.take_piece h m)) hi
  have hb : (wind μ B (r.reverse.take m) y)^2 ≤ outside s B y :=
    Shell.sum_bound h.scope (Shell.quiet_wind (Palm.take_piece h.reverse m)) hi
  simp only [picture,he,sum_empty,sub_zero,cross,abs_mul]
  nlinarith only [ha,hb,sq_abs (wind μ B (r.take m) y),
    sq_abs (wind μ B (r.reverse.take m) y),
    sq_nonneg (|wind μ B (r.take m) y|-|wind μ B (r.reverse.take m) y|)]

theorem on_shield (h : Under μ s r B y) (hm : steps μ s ≤ m) (hl : m ≤ r.length)
    (hi : inner s ≤ outer s ∧ inner s ≤ 20*radius s) :
    |cross μ m y (r,B)-picture μ s y (r,B)| ≤ outside s B y + nearCost s B y := by
  have ht := zero_lt_one.trans_le h.scope.one
  by_cases hs : occupied B y (inner s)
  · apply le_add_of_nonneg_of_le (out_nn ..)
    rw [nearCost,Ledger.one,ite_eq_left hs,one_mul]
    by_cases he : ∀ x ∈ closeSet s B y, second B y x (outer s)
    · exact le_add_of_nonneg_of_le (rate_nn ht) (multiple h m hs he)
    push Not at he
    obtain ⟨x,hx,hn⟩ := he
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have hu : closeSet s B y = {x} := by
      ext z;rw [mem_singleton]
      refine ⟨fun hz => ?_,fun e => e.symm ▸ hx⟩
      obtain ⟨hc,hd⟩ := mem_inter.mp hz
      by_contra hz
      exact hn ⟨z,Near.mono hc hi.1,Ne.symm hz,hb,hd⟩
    simp only [picture,hu,sum_singleton]
    exact le_add_of_le_of_nonneg (cross_term h hm hl hi.2 hb ha hn) (debit_nn ..)
  exact le_add_of_le_of_nonneg (distant h m hs) (near_nn ht ..)

end Dyson.Crossing
