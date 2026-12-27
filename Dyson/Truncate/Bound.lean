module
public import Dyson.Truncate.Total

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

theorem add_all (hk : ∀ i, |wind μ B r i| ≤ K) (c : Tick L) (n : ℕ) (hn : 0 < n) :
    |strokeAt (signal μ B r) c|^n + μ.d*(∑ e, |signal μ B r e|^n) ≤
    Flood.base μ B c * ceiling K^n := by
  have hp : 0 ≤ ceiling K := ceiling_nn ((abs_nonneg _).trans (hk 0))
  have he := sum_le_sum (s:=univ) fun e _ => street hk (some e) n hn
  have hu : ∑ a : Edge L, occ (some a) B = 6*Information.census B :=
    count_edges (fun i => Labels.seen i B)
  simp only [strokeAt,← Finset.sum_mul,hu] at he
  apply (add_le_add (street hk c n hn) (mul_le_mul_of_nonneg_left he μ.nn)).trans
  unfold Flood.base
  linarith only [mul_nonneg (occ_nn c B) (pow_nonneg hp n)]

theorem net_price (hk : ∀ i, |wind μ B r i| ≤ K) (c : Tick L) :
    |net μ (signal μ B r) c| ≤ Flood.base μ B c * ceiling K := by
  have he := add_all hk c 1 (by decide);simp only [pow_one] at he
  apply (abs_sub ..).trans;apply le_trans _ he
  rw [abs_mul,abs_of_nonneg μ.nn]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) μ.nn)

theorem var_price (hk : ∀ i, |wind μ B r i| ≤ K) (c : Tick L) :
    expense μ (signal μ B r) c ≤ Flood.base μ B c * ceiling K^2 := by
  simpa only [sq_abs,expense] using add_all hk c 2 (by decide)

theorem absolute (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    |Energy.billNet μ B r| ≤ tally μ B r*ceiling (2*tally μ B r) := by
  rw [mul_comm,Cuts.tally,← Cuts.scale]
  apply Cuts.bound;intro a c b he;rw [mul_comm]
  apply net_price;intro i
  apply (point ..).trans
  change 2*tally μ (travel B a) a.reverse ≤ 2*tally μ B r
  rw [Cuts.tally_reverse,he,Cuts.tally_join]
  gcongr;exact le_add_of_nonneg_right (Cuts.tally_nn ..)

theorem actual (hs : Grouped μ B r K) (hn : 1+duration μ r ≤ 2^n) :
    budget μ (signal μ) B r ≤ tally μ B r*(ceiling (Drag.fare K n))^2 := by
  rw [mul_comm,Cuts.tally,← Cuts.scale]
  apply Cuts.mono;intro a c b he;rw [mul_comm]
  apply var_price;intro i
  subst r;apply Drag.amplitude hs.left.rev
  rw [duration_reverse];rw [duration_join] at hn;linarith only [hn,duration_nn μ (c::b)]

end Dyson.Truncate
