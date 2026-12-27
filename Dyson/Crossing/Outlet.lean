module
public import Dyson.Crossing.Estimate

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

def outlet (C s : ℝ) := (outerFee C s+innerFee s)+(spillCost C s+spillCost C s)

theorem outlet_order (hc : 0 < C) : Size (-(81/50)) (outlet C) :=
  ((outer_order hc).sum inner_order).sum ((spill_fast hc _).sum (spill_fast hc _))

theorem outlet_mean (hc : Clean G₁ hh C) (hs : Ready s)
    (hi : inner s ≤ outer s ∧ inner s ≤ 20*radius s)
    (hm : steps G₁.p s ≤ m) (hl : m ≤ G₁.n+G₁.n) (y : Site L) :
    G₁.lot hh (fun a => |cross G₁.p m y a - picture G₁.p s y a|) ≤ outlet C s := by
  have hv := spill_mean hc hs m y
  have hg : G₁.lot hh (fun a => spill G₁.p s m y (a.1.reverse,a.2)) ≤ spillCost C s :=
    (Rotation.reflect G₁.p _ hh _).trans_le hv
  apply le_trans _ (add_le_add (add_le_add (outer_mean hc y) (inner_mean hc hs y))
    (add_le_add hv hg))
  rw [← Avg.add,← Avg.add,← Avg.add]
  apply play_mono;intro r hr B _
  by_cases he : Shield G₁.p y s (r,B)
  · apply le_add_of_le_of_nonneg (on_shield (hc.under hs.1 hr he) hm (hr.symm ▸ hl) hi)
    exact add_nonneg (spill_nn ..) (spill_nn ..)
  exact le_add_of_nonneg_of_le (add_nonneg (out_nn ..) (near_nn G₁.time ..))
    (bad G₁.p s m y (r,B) he)

theorem picture_sum (μ : Mesh L) (s : ℝ) (a : Play L) :
    (∑ y, picture μ s y a) = localSum μ s (inner s) (steps μ s) a := by
  have he (y : Site L) : closeSet s a.2 y =
      a.2.filter (fun x => y ∈ ball x (inner s)) := by
    ext x;rw [closeSet,mem_inter,mem_filter,and_comm]
    exact and_congr_right fun _ => ⟨fun h => Near.symm h,fun h => Near.symm h⟩
  simp only [picture,he,sum_filter]
  rw [sum_comm];apply sum_congr rfl;intro x _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter];rfl

def joint (μ : Mesh L) (m : ℕ) (a : Play L) := ∑ y, cross μ m y a

def seam (g : Grid L s) (hh : 0 ≤ h) (m : ℕ) :=
  g.lot hh (joint g.p m)/Gas.vol L

theorem crossing (hc : Clean G₁ hh C) (hs : Ready s)
    (hi : inner s ≤ outer s ∧ inner s ≤ 20*radius s)
    (hm : steps G₁.p s ≤ m) (hl : m ≤ G₁.n+G₁.n) :
    |seam G₁ hh m - G₁.lot hh (localSum G₁.p s (inner s) (steps G₁.p s))/Gas.vol L| ≤
      outlet C s := by
  unfold seam joint
  rw [show localSum G₁.p s (inner s) (steps G₁.p s) = fun a => ∑ y, picture G₁.p s y a from
    funext (fun a => (picture_sum ..).symm)]
  rw [← sub_div,abs_div,abs_of_pos (Gas.vol_pos L),div_le_iff₀ (Gas.vol_pos L),mul_comm]
  apply (Avg.difference ..).trans
  simp only [← sum_sub_distrib]
  apply (Avg.mono _ (fun _ => abs_sum_le_sum_abs ..)).trans
  rw [Avg.sum]
  apply (sum_le_card_nsmul _ _ _ (fun y _ => outlet_mean hc hs hi hm hl y)).trans_eq
  rw [nsmul_eq_mul,card_univ]

theorem M5 :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, ∀ m, g.n ≤ m → m ≤ g.n+g.n →
      |seam g hh.le m| ≤ s^(-(161/100):ℝ) := by
  obtain ⟨C,hc,hu⟩ := Census.clean
  have hv := ((outlet_order hc).sum (Pause.pivot_size.weaken (by norm_num))).bound
    (by norm_num : -(81/50:ℝ) < -(161/100))
  filter_upwards [hu,Palm.ready,scales,Pause.enough,Pause.localEst,hv] with s hs ht hi hl hx hb h hh
  filter_upwards [hs h hh,hx h hh] with k hk he
  filter_upwards [hk,he] with g hg he' m hm hr
  have hy := Pause.room_steps g ht.1.one hl
  have ha := crossing hg ht hi (show steps g.p s ≤ m by omega) hr
  rw [← sub_zero (seam g hh.le m)]
  apply (abs_sub_le _ (g.lot hh.le (localSum g.p s (inner s) (steps g.p s))/Gas.vol (side k)) _).trans
  rw [sub_zero]
  exact (add_le_add ha he').trans hb

end Dyson.Crossing
