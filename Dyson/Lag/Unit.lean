module
public import Dyson.Lag.Cut

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

def price (s : ℝ) := 2*s^(-(19/20):ℝ)

theorem price_pos (hs : 0 < s) : 0 < price s := by unfold price;positivity

def Controlled (g : Grid L s) (hh : 0 ≤ h) :=
  ∀ F : Pool.Field L, form g hh F ≤ 1 → |pair g hh F (advance g.p)| ≤ price s

theorem ready :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1/2 →
      ∀ᶠ k in atTop, ∀ᶠ g in fine (Core.side k) s, Controlled g hh.le := by
  obtain ⟨C,hC,hc⟩ := Link.sample
  have ht := (Scales.estimate (C:=C)).bound (by norm_num : (-1:ℝ) < -(19/20))
  obtain ⟨A,hA,ha⟩ := ht
  filter_upwards [hc,hA,eventually_gt_atTop (0:ℝ)] with s hs hmem hpos
  intro h hh hhalf
  have hL := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Dilute.side_top
  have hd := hL.inv_tendsto_atTop
  filter_upwards [hs h hh,hL.eventually (eventually_ge_atTop (1-exp (-h))⁻¹),
    hd.eventually_lt_const (Growth.dust_pos s),
    ((waste_zero s h).comp Dilute.side_top).eventually_lt_const
      (by positivity : 0 < s^(-(19/20):ℝ))] with k hk hsize hfar hw
  filter_upwards [hk] with g hg
  intro F hf
  let T : World C := ⟨hC,s,h,hh.le,k,g,hg,hfar.le,cutoff g F,masked hhalf hh hf hsize⟩
  have hp : |pair g hh.le (cutoff g F) (advance g.p)| ≤ s^(-(19/20):ℝ) :=
    ha (show T ∈ World.s ⁻¹' A from hmem)
  have he := (abs_sub_le (pair g hh.le F (advance g.p))
    (pair g hh.le (cutoff g F) (advance g.p)) 0)
  rw [sub_zero,sub_zero] at he
  exact he.trans ((add_le_add ((missing hg hh hf).trans hw.le) hp).trans_eq (two_mul _).symm)

end Dyson.Lag
