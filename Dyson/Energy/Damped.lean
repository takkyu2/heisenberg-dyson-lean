module
public import Dyson.Energy.Apply
public import Dyson.Energy.Reserve

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

def rateCost (s : ℝ) := s^(1/5:ℝ)

theorem rate_ge (hs : 1 ≤ s) : 1 ≤ rateCost s := one_le_rpow hs (by norm_num)

def limitCost (C s : ℝ) :=
  (priorCost s+1/s^(2:ℝ))/rateCost s + rateCost s*(6*s*Shell.pairCost C s)
def finalCost (C s : ℝ) := limitCost C s + 1/s^(2:ℝ)

theorem cost_order (hc : 0 < C) : Size (-(17/10)) (finalCost C) := by
  have he := (Size.const 1).div 2
  have ht := ((prior_order.sum (he.weaken (by norm_num))).div (1/5)).weaken
    (by norm_num : -(3/2:ℝ)-1/5 ≤ -(17/10))
  have hv := (Size.rpow (1/5)).mul (((Size.const 6).mul Size.id).mul (Shell.pair_order hc))
  exact (ht.sum (hv.weaken (by norm_num))).sum (he.weaken (by norm_num))

theorem budget_le (hc : Clean G₁ hh C) (hs : Ready s) (hm : m ≤ G₁.n+G₁.n) :
    G₁.lot hh (fun a => budget G₁.p (Shell.residual G₁.p) a.2 (a.1.take m)) ≤
    Gas.vol L*(6*s*Shell.pairCost C s) := by
  have he : (m:ℝ)*G₁.p.d ≤ s := (mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ ↑(G₁.n+G₁.n) by exact_mod_cast hm) G₁.p.nn).trans_eq G₁.length
  have ht := Shell.pair_nn C s;have := Gas.vol_pos L
  apply (premium_bound hc hs hm).trans
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 6*Gas.vol L*Shell.pairCost C s)).trans_eq
    (by ring)

theorem damped (hc : Clean G₁ hh C) (hs : Ready s) (hm : m ≤ G₁.n+G₁.n)
    (hl : s^(2:ℝ) ≤ Gas.vol L) :
    G₁.lot hh (fun a => |driftNet G₁.p (Shell.residual G₁.p) a.2 (a.1.take m)|) ≤
    Gas.vol L*limitCost C s := by
  have hv := G₁.time
  have he := estimate_abs G₁.p _ hh (Shell.residual G₁.p) hm (rateCost s) (choice hv)
  have hr := zero_lt_one.trans_le (rate_ge hs.1.one)
  apply le_of_mul_le_mul_left _ hr
  apply he.trans
  have ht := mul_le_mul_of_nonneg_left (size_bound hc.pins)
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (log_nonneg hs.1.one))
  have hb := mul_le_mul_of_nonneg_left (budget_le hc hs hm) (sq_nonneg (rateCost s))
  have hu : 1 ≤ Gas.vol L*(1/s^(2:ℝ)) := by rw [← mul_div_assoc,mul_one,one_le_div (by positivity)];exact hl
  apply le_trans (add_le_add (add_le_add (add_le_add (le_refl _) ht) hb) hu)
  unfold limitCost priorCost
  field_simp;exact le_of_eq (by ring)

def gap (μ : Mesh L) (m : ℕ) (a : Play L) :=
  deviation μ a.2 (a.1.take m) - ∑ i ∈ a.2, fee μ i (a.1.take m)

theorem M4a (hc : Clean G₁ hh C) (hs : Ready s) (hm : m ≤ G₁.n+G₁.n)
    (hl : s^(2:ℝ) ≤ Gas.vol L) (ht : G₁.p.d*toll L s h ≤ 1) :
    G₁.lot hh (fun a => |gap G₁.p m a|) ≤ Gas.vol L*finalCost C s := by
  have hv := G₁.time
  have hu : 1 ≤ Gas.vol L*(1/s^(2:ℝ)) := by
    rw [← mul_div_assoc,mul_one,one_le_div (by positivity)];exact hl
  rw [finalCost,mul_add]
  apply le_trans _ (add_le_add (damped hc hs hm hl) ((erase_lot G₁ hh m).trans (ht.trans hu)))
  rw [← Avg.add];apply Avg.mono;intro a
  rw [gap,balance,show ∀ x y z : ℝ, x+y-z-x=y-z by intros;ring]
  exact abs_sub ..

theorem adjusted :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
      ∀ᶠ g in fine (side k) s, Clean g hh.le C ∧ s^(2:ℝ) ≤ Gas.vol (side k) ∧
        g.p.d*toll (side k) s h ≤ 1 := by
  obtain ⟨C,hc,he⟩ := clean
  refine ⟨C,hc,?_⟩
  filter_upwards [he] with s hs h hh
  filter_upwards [hs h hh,Core.Dilute.side_volume.eventually (eventually_ge_atTop (s^(2:ℝ)))]
    with k hk hw
  filter_upwards [hk,(toll_vanish (side k) s h).eventually_le_const one_pos] with g hg ht using
    ⟨hg,hw,ht⟩

end Dyson.Energy
