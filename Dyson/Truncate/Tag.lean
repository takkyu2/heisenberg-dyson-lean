module
public import Dyson.Truncate.Clip

@[expose] public section
noncomputable section
namespace Dyson.Truncate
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

open Influx Information Stride

def charge (s : ℝ) := √(riskAt s)*√(cost4 s) +
  (cap s*(spent/s^(9/4:ℝ)) + 2*(capacity s * (√(chance s)*√(cost4 s))+dust s))

theorem capacity_size : Size (-(3/2)) capacity :=
  ((Size.const _).div _).weaken (by norm_num)

theorem charge_size : Size (-(7/4)) charge := by
  have h1 := riskAt_fast.root.mul cost4_size.root
  have h2 := cap_size.mul ((Size.const spent).div (9/4))
  have h3 := (capacity_size.mul_fast (chance_fast.root.mul cost4_size.root)).sum dust_fast
  exact (h1 _).sum ((h2.weaken (by norm_num)).sum ((h3.const 2) _))

theorem one_tag {g : Grid L s} (hc : Clean g hh C) (hf : Fine g.p s) (hs : 2 ≤ s)
    (he : Close g hh)
    (hz : |paired g h (fee g.p)-money g.p g.n s (exp (-h)) (periods s)| ≤ dust s) :
    |payback g hh (fee g.p) - 2*money g.p g.n s (exp (-h)) (periods s)| ≤ charge s := by
  have ht : 0 < cap s := by
    have ha := cap_nn g.time.le;have hb : 0 < gauge s := by linarith [hf.high]
    have := g.time;unfold cap;positivity
  have ha := he.scaled ht (visible g.p g.time.le)
  apply (abs_sub_le _ (payback g hh (less g.p s)) _).trans
  apply add_le_add (pay_clip hc hf)
  apply (abs_sub_le _ (2*paired g h (less g.p s)) _).trans
  apply add_le_add ha
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sub_le _ (paired g h (fee g.p)) _).trans
  rw [abs_sub_comm (paired g h (less g.p s))]
  exact add_le_add (pair_clip hh hf hs) hz

theorem mark_sum (g : Grid L s) (hh : 0 ≤ h) (f : Family L) :
    payback g hh f =
      g.lot hh (fun a => ∑ i ∈ a.2, f i (a.1.take g.n)) / Gas.vol L := by
  rw [payback,open_sample,pick_exchange]
  simp only [pick_eq,Information.mark,Information.half,Entry.before,Labels.seen,Ledger.one,
    ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,Avg.div]

def workShift (g : Grid L s) (hh : 0 ≤ h) :=
  g.lot hh (fun a => deviation g.p a.2 (a.1.take g.n)) / Gas.vol L

theorem half_energy {g : Grid L s} (hc : Clean g hh C) (hs : Ready s)
    (hl : s^(2:ℝ) ≤ Gas.vol L) (ht : g.p.d*Energy.toll L s h ≤ 1) :
    |workShift g hh - payback g hh (fee g.p)| ≤ Energy.finalCost C s := by
  rw [workShift,mark_sum,← sub_div,abs_div,abs_of_pos (Gas.vol_pos L),
    div_le_iff₀ (Gas.vol_pos L),mul_comm]
  apply (Avg.difference ..).trans
  exact Energy.M4a hc hs (Nat.le_add_right ..) hl ht

theorem many (L : ℕ) [NeZero L] (s : ℝ) :
    ∀ᶠ g in fine L s, g.p.d*(s*Energy.width L) ≤ dust s := by
  have h := (Grid.vanishes L s).mul_const (s*Energy.width L)
  rw [zero_mul] at h;exact h.eventually_le_const (dust_pos s)

theorem M3 :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
      ∀ᶠ g in fine (side k) s,
        |workShift g hh.le - 2*money g.p g.n s (exp (-h)) (periods s)| ≤ s^(-(33/20):ℝ) := by
  obtain ⟨C,hc,he⟩ := Energy.adjusted
  have hd := ((Energy.cost_order hc).sum (charge_size.weaken (by norm_num))).bound
    (by norm_num : -(17/10:ℝ) < -(33/20))
  filter_upwards [he,Stride.D13,hd,Palm.ready,gauge_inf.eventually (eventually_ge_atTop 54),
    eventually_ge_atTop (2:ℝ)] with s hs hu ht hr hx hl h hh
  filter_upwards [hs h hh,hu h hh] with k hk hv
  filter_upwards [hk,hv,many (side k) s,Redraw.available (side k) s] with g ha hb hm hz
  have hf : Fine g.p s := ⟨hr.1,hx,ha.1.slow,ha.1.wide,hm⟩
  exact (abs_sub_le _ (payback g hh.le (fee g.p)) _).trans
    ((add_le_add (half_energy ha.1 hr ha.2.1 ha.2.2)
      (one_tag ha.1 hf hl hb (hz h hh.le hl))).trans ht)

end Dyson.Truncate
