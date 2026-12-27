module
public import Dyson.Growth.Slow
public import Dyson.Information.Limit
public import Dyson.Core.Dilute.Positive

@[expose] public section
noncomputable section
namespace Dyson.Census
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

open Core.Dilute Core.HalfPlane Core.Sweeps Core.Sweeps.Circuit

def cost (s : ℝ) := (2+Cmag)/s^(3/2:ℝ)

def Joint (g : Grid L s) (hh : 0 ≤ h) : Prop :=
  ∀ D : Finset (Site L), g.lot hh (fun a => Ledger.one (D ⊆ a.2)) ≤ (D.card * cost s)^D.card

theorem cost_pos (ht : 0 < s) : 0 < cost s := by have := Cmag_pos;unfold cost;positivity
theorem cost_size : Size (-(3/2)) cost := ((Size.const _).div _).weaken (by norm_num)

theorem pins {m : ℕ} (hs : Bracket s m) (hc : Cold m) (hh : 0 < h) :
    ∀ᶠ k in atTop, ∀ D : Finset (Site (side k)), D.Nonempty →
      marked (heat (side k) s) (exp (-h)) D < (D.card*cost s)^D.card := by
  have hz := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht : Tendsto (fun n => modeTerm (side n) 1 (Real.exp (-h))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 8*((1:ℕ):ℝ))).div_atTop
      (side_volume.const_mul_atTop (sub_pos.mpr hz))
  have hp := hs.pos
  filter_upwards [side_top.eventually hc.large,
    side_top.eventually (end_eventually (smallRate_pos m) hz (testsAt m)),
    ht.eventually_lt_const (show 0 < 2/s^(3/2:ℝ) by positivity)] with k hl hu hm D hd
  apply ((Pinned.free hs.pos.le).test hs hc (hl inferInstance)
    ⟨(exp_pos _).le,hu inferInstance⟩ D).trans_lt
  have h0 := card_pos.mpr hd
  apply pow_lt_pow_left₀ _ (mul_nonneg (Nat.cast_nonneg _) (rateAt_pos m hz).le) h0.ne'
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast h0)
  rw [cost,add_div,rateAt];apply add_lt_add_of_lt_of_le hm
  have hi := dyad_pos m
  rw [fineRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),Cmag]
  exact (mul_le_mul_of_nonneg_left hs.physical amplitude_pos.le).trans_eq (mul_assoc ..).symm

theorem joint : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, Joint g hh.le := by
  filter_upwards [bracket_eventually cold_eventually] with s hs h hh
  obtain ⟨m,hm,hc⟩ := hs
  filter_upwards [pins hm hc hh] with k hk
  unfold Joint;rw [eventually_all]
  intro D
  rcases D.eq_empty_or_nonempty with rfl|hd
  · filter_upwards with g;rw [card_empty,pow_zero];exact Avg.le _ fun _ => one_le _
  exact (Information.marked _ hm.pos.le hh.le D).eventually_le_const (hk D hd)

theorem Joint.two (hj : Joint G₁ hh) (he : x ≠ y) :
    G₁.lot hh (fun a => Ledger.one (x ∈ a.2 ∧ y ∈ a.2)) ≤ (2*cost s)^2 := by
  simpa [he,Finset.insert_subset_iff] using hj {x,y}

end Dyson.Census
