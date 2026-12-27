module
public import Dyson.Contact.Box
public import Dyson.Census.Marked

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

open Dyson.Census
open Dyson.Core.Layer (clock_perm phase pin_pos)

theorem density_le (hL : 3 ≤ L) (hs : 0 < s) (hh : 0 ≤ h)
    (hj : ∀ᶠ g in fine L s, Joint g hh) (i : Site L) : avoidProb L s h i ≤ cost s := by
  have := Grid.available hL hs
  have hu : Tendsto (fun g : Grid L s => g.lot hh (fun a => Labels.seen i a.2))
      (fine L s) (𝓝 (avoidProb L s h i)) := by
    rw [← Labels.observed (q:=1) hs.le h i,clock_perm s h (fun τ => Labels.draw h τ (Labels.seen i))]
    simp only [Grid.lot,play_eq]
    exact (transfer (L:=L) s (fun τ => phase h τ * Labels.draw h τ (Labels.seen i))).div
      (Grid.total_limit L s h) (pin_pos hs.le h).ne'
  apply le_of_tendsto hu
  filter_upwards [hj] with g hg
  simpa [Labels.seen] using hg {i}

def Bounds (g : Grid L s) (hh : 0 ≤ h) : Prop :=
  ∀ N : ℕ, N ≤ L → ∀ [NeZero N], ∀ x : Site L,
    g.lot hh (fun a => block N x a ^ 2) ≤ 128*s*cost s ∧
    g.lot hh (fun a => block N x a ^ 4) ≤ 4096*s^2*(2+8*cost s)

theorem J3 : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, Bounds g hh.le := by
  filter_upwards [joint,eventually_ge_atTop (1:ℝ)] with s hj hs h hh
  have ht := zero_lt_one.trans_le hs
  filter_upwards [hj h hh] with k hk
  have hp := density_le (by unfold side;omega) ht hh.le hk
  have hl : ∀ᶠ g in fine (side k) s, ∀ N ∈ Iic (side k), ∀ [NeZero N], ∀ x : Site (side k),
      g.lot hh.le (fun a => block N x a ^ 2) ≤ 128*s*cost s ∧
      g.lot hh.le (fun a => block N x a ^ 4) ≤ 4096*s^2*(2+8*cost s) := by
    rw [eventually_all_finset]
    intro N hn
    rw [eventually_all]
    intro inst
    rw [eventually_all]
    intro x
    filter_upwards [combined ht.le hh.le (affordable hs N x) (cost_pos ht) hp] with g hg
    simp only [box_current hs (mem_Iic.mp hn),mul_pow,Avg.scale,sq_sqrt ht.le,
      show (√s)^4 = s^2 by rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt ht.le]]
    constructor
    · apply (mul_le_mul_of_nonneg_left hg.1 (by positivity : 0 ≤ (2:ℝ)^2*s)).trans_eq;ring
    · apply (mul_le_mul_of_nonneg_left hg.2 (by positivity : 0 ≤ (2:ℝ)^4*s^2)).trans_eq;ring
  simpa only [Bounds,mem_Iic] using hl

end Dyson.Contact
