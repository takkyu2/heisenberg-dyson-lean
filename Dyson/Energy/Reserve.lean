module
public import Dyson.Energy.Shift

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

def reserve (μ : Mesh L) (A : Rewards L) (m : ℕ) (a : Play L) :=
  ∑ e, μ.d * (accent μ e a.1 * A a.2 (a.1.take m) e ^2 + A a.2 (a.1.take m) e ^2)

theorem reserve_eq (μ : Mesh L) (A : Rewards L) (hm : m < r.length) (B : Finset (Site L)) :
    budget μ A B (r.take (m+1)) =
    budget μ A B (r.take m)+reserve μ A m (look m (r,B)) := by
  obtain ⟨c,w,_,ht,hd⟩ := split_last hm
  rw [ht,budget_end,reserve,look_back hm.le,by_edge]
  congr 1
  apply sum_congr rfl;intro e _
  rw [mul_add,← mul_assoc,look_bill hm hd];rfl

theorem reserve_mean (hc : Clean G₁ hh C) (hs : Ready s) (hm : m < G₁.n+G₁.n) :
    G₁.lot hh (reserve G₁.p (Shell.residual G₁.p) m) ≤
      G₁.p.d*(6*Gas.vol L*Shell.pairCost C s) := by
  unfold reserve
  simp only [Avg.sum,Avg.scale,Avg.add]
  apply (sum_le_card_nsmul _ _ (G₁.p.d*(Shell.pairCost C s+Shell.pairCost C s))
    (fun e _ => mul_le_mul_of_nonneg_left (add_le_add
      (Shell.pair_bound (force hc hs e hm) hs.1 e)
      (by simpa only [one_mul] using Shell.pair_bound (Palm.plain hc hs m) hs.1 e)) G₁.p.nn)).trans
  rw [nsmul_eq_mul,card_univ,show Fintype.card (Edge L) = Fintype.card (Site L)*3 by
    rw [Fintype.card_prod,Fintype.card_fin],Gas.vol]
  push_cast;exact le_of_eq (by ring)

theorem premium_bound (hc : Clean G₁ hh C) (hs : Ready s) (hm : m ≤ G₁.n+G₁.n) :
    G₁.lot hh (fun a => budget G₁.p (Shell.residual G₁.p) a.2 (a.1.take m)) ≤
      m*G₁.p.d*(6*Gas.vol L*Shell.pairCost C s) := by
  induction m with
  | zero => simp [budget,Avg.const]
  | succ m ih =>
    have ht := add_le_add (ih (by omega)) (reserve_mean hc hs hm)
    unfold Grid.lot at ht
    rw [← stationary G₁.p _ hh (show m ≤ G₁.n+G₁.n by omega)
      (reserve G₁.p (Shell.residual G₁.p) m)] at ht
    rw [← Avg.add] at ht
    apply le_trans _ (ht.trans_eq (by push_cast;ring))
    apply play_mono;intro r hr B _
    exact (reserve_eq G₁.p _ (show m < r.length by omega) B).le

end Dyson.Energy
