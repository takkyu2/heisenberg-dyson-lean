module
public import Dyson.Census.Surround
public import Dyson.Rotation.Cost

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

attribute [local irreducible] Geometry.ball

def Shield (μ : Mesh L) (i : Site L) (s : ℝ) (a : Play L) :=
  Surround μ i s a.1 ∧ Surround μ i s a.1.reverse ∧
  ¬crowded (ball i (20*radius s)) a.2 (quota s) ∧ μ.d*hits a.1 ≤ dust s^2

def risk (C s : ℝ) := warning C s+(warning C s+(exp (-(height s:ℝ))+dust s))

theorem risk_fast (hc : 0 < C) : Fast (risk C) :=
  (warning_fast hc).sum ((warning_fast hc).sum (crowd_fast.sum dust_fast))

structure Clean (g : Grid L s) (hh : 0 ≤ h) (C : ℝ) : Prop where
  slow : Slow g.p
  wide : 12*(s+22) < L
  pins : Joint g hh
  law : Tracks.Dominates g h (dust s)
  safe : ∀ i : Site L, g.lot hh (fun a => Ledger.one (¬Shield g.p i s a)) ≤ risk C s

theorem clean :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
      ∀ᶠ g in fine (side k) s, Clean g hh.le C := by
  obtain ⟨C,hC,hb⟩ := Visit.barriers 82
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hc,?_⟩
  filter_upwards [joint,crowd,Tracks.T1,gauge_inf.eventually (eventually_ge_atTop 54),
    eventually_gt_atTop (0:ℝ)] with s hs hr ht hg hp h hh
  filter_upwards [hs h hh,ht h hh,hb (1/s) (by positivity),
    side_limit.eventually (eventually_gt_atTop (12*(s+22)))] with k hk hT hb' hw
  obtain ⟨U,hu⟩ := hb'
  filter_upwards [hk,hT _ (dust_pos s),Rotation.slow (side k) s,delay (side k) s hh.le]
    with g hj hm hl hd
  refine ⟨hl,hw,hj,hm,fun i => ?_⟩
  have hu' := surround_tail hc hu hm hh.le hl hg i
  have hv : g.lot hh.le (fun a => Ledger.one (¬Surround g.p i s a.1.reverse)) ≤ warning C s :=
    (Rotation.reflect g.p _ hh.le (fun a => Ledger.one (¬Surround g.p i s a.1))).trans_le hu'
  apply fail _ hu';apply fail _ hv;apply fail
  · simpa only [not_not] using hr hj i
  simpa only [not_le] using hd

end Dyson.Census
