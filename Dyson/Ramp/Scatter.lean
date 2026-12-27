module
public import Dyson.Ramp.Stage
public import Dyson.Census.Marked

@[expose] public section
noncomputable section
namespace Dyson.Ramp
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
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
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
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

open Dyson.Core.Bridge (Spacious Bright Sufficient sufficient rate_scale rateBase)
open Dyson.Core.Dilute (side_top dyad dyad_pos smallRate bracket_eventually heat marked)

theorem spare : ∀ᶠ s : ℝ in atTop, ∀ m, Bracket s m → smallRate m < cut s^6 := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < -(3/25)*8+1 by norm_num)).eventually
    (eventually_gt_atTop ((2:ℝ)^88)),eventually_gt_atTop (0:ℝ)] with s he hs m hm
  rw [rate_scale]
  apply pow_lt_pow_left₀ _ (by unfold rateBase;exact (inv_pos.mpr (dyad_pos m)).le) (by decide)
  rw [rateBase,inv_lt_iff_one_lt_mul₀ (dyad_pos _)]
  have hu : (2:ℝ)^88 < cut s^8*s := by
    rw [cut,← rpow_mul_natCast hs.le]
    rw [rpow_add hs,rpow_one] at he;exact he
  have hv := hu.trans_le (mul_le_mul_of_nonneg_left hm.2 (pow_nonneg (rpow_pos_of_pos hs _).le 8))
  by_contra! hn
  rw [mul_comm] at hn
  have hk := pow_le_one₀ (mul_nonneg (dyad_pos _).le
    (show 0 ≤ cut s from (rpow_pos_of_pos hs _).le)) hn (n:=8)
  rw [mul_pow] at hk
  linarith

def SparseLaw (g : Grid L s) (hh : 0 ≤ h) : Prop :=
  ∀ S : Finset (Site L), S.Nonempty → Sparse S → S.card^128 ≤ 6^128*L →
    g.lot hh (fun a => one (S ⊆ a.2)) ≤ (cut s^6)^S.card

theorem bright (hh : 0 < h) : ∀ᶠ k in atTop, Bright (Core.side k) (exp (-h)) := by
  have hp := exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht := (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp side_limit
  filter_upwards [(ht.const_mul_atTop (pow_pos (sub_pos.mpr hp) 2)).eventually
    (eventually_ge_atTop 1)] with k hk
  exact ⟨⟨(exp_pos _).le,hp⟩,hk⟩

theorem sparse_law : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (Core.side k) s, SparseLaw g hh.le := by
  filter_upwards [bracket_eventually sufficient,spare] with s he hu h hh
  obtain ⟨m,hs,hc⟩ := he
  filter_upwards [side_top.eventually hc.large,bright hh] with k hl hz
  have hw := hl inferInstance
  unfold SparseLaw;rw [eventually_all];intro S
  by_cases hf : S.Nonempty ∧ Sparse S ∧ S.card^128 ≤ 6^128*(Core.side k)
  · obtain ⟨h1,h2,h3⟩ := hf
    have ha := (Pinned.free hs.pos.le).sparse hs hc.1 hw.big (hw.edge hz) h1 h2 (hw.probe hz h3)
    have hb := ha.trans_lt (pow_lt_pow_left₀ (hu m hs) (Dilute.smallRate_pos _).le
      (card_pos.mpr h1).ne')
    filter_upwards [(Information.marked _ hs.pos.le hh.le S).eventually_le_const hb]
      with g hg _ _ _ using hg
  filter_upwards with g h1 h2 h3 using (hf ⟨h1,h2,h3⟩).elim

end Dyson.Ramp
