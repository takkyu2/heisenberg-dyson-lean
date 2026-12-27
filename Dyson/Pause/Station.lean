module
public import Dyson.Pause.Pay

@[expose] public section
noncomputable section
namespace Dyson.Pause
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

theorem team_congr {F G : Play L → ℝ} (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h)
    (he : ∀ r : Story L, r.length = n → ∀ B, travel B r = B → F (r,B) = G (r,B)) :
    team μ n hh F = team μ n hh G := by
  exact le_antisymm (play_mono (fun r hr B hb => (he r hr B hb).le))
    (play_mono (fun r hr B hb => (he r hr B hb).ge))

theorem spin_avg (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (hm : m ≤ n) (F : Play L → ℝ) :
    team μ n hh (fun a => F (Rotation.spin m a)) = team μ n hh F := by
  rw [← Nat.add_sub_of_le hm];exact Rotation.exchange ..

def localSum (μ : Mesh L) (s : ℝ) (R m : ℕ) (a : Play L) :=
  ∑ x ∈ a.2, both μ s R x (a.1.reverse.take m) (a.1.take m)

theorem shift (μ : Mesh L) (s : ℝ) (R : ℕ) (hr : n ≤ r.length)
    (hm : m+m ≤ n) (B : Finset (Site L)) :
    (∑ i ∈ B, pivot μ s R m i (r.take n)) = localSum μ s R m (Rotation.spin m (r,B)) := by
  have ha : m ≤ r.length := by omega
  have hb : m ≤ (r.drop m).length := by rw [List.length_drop];omega
  have hu : (r.take m).length = m := by rw [List.length_take,min_eq_left ha]
  have hv : ((r.drop m).take m).length = m := by rw [List.length_take,min_eq_left hb]
  have hw (i : Site L) :
      pivot μ s R m i (r.take n) = both μ s R (dest (r.take m) i)
        (r.take m).reverse ((r.drop m).take m) := by
    rw [pivot_short μ s R m i (r.take n),List.take_take,min_eq_left hm,List.take_add]
    exact at_pair μ s R m i hu hv
  have he : (r.drop m++r.take m).take m = (r.drop m).take m :=
    List.take_append_of_le_length hb
  simp only [hw,localSum,Energy.look_back ha B,Rotation.spin,he,List.reverse_append,
    List.take_left' (by rw [List.length_reverse,hu] : (r.take m).reverse.length = m)]
  rw [travel,sum_image (dest _).injective.injOn]

theorem identity (g : Grid L s) (hh : 0 ≤ h) (R : ℕ) (hm : m+m ≤ g.n) :
    payback g hh (pivot g.p s R m) = g.lot hh (localSum g.p s R m) / Gas.vol L := by
  rw [Truncate.mark_sum]
  change team _ _ _ _ / _ = team g.p (g.n+g.n) hh _ / _
  rw [← spin_avg g.p _ hh (show m ≤ g.n+g.n by omega) (localSum g.p s R m)]
  congr 1;apply team_congr;intro r hr B _
  exact shift g.p s R (by omega : g.n ≤ r.length) hm B

theorem localEst :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s,
      |g.lot hh.le (localSum g.p s (inner s) (steps g.p s)) / Gas.vol (side k)| ≤ pivotCost s := by
  obtain ⟨C,_,hc⟩ := Census.clean
  filter_upwards [scope,gauge_inf.eventually (eventually_ge_atTop 54),hc,Stride.D13,enough,
    eventually_ge_atTop (4:ℝ)] with s hs hx hu hd hl ht h hh
  filter_upwards [hu h hh,hd h hh] with k hk hk'
  filter_upwards [hk,hk',small_bill (side k) s,Truncate.many (side k) s] with g ha hb hy hm
  have hr := room_steps g hs.one hl
  rw [← identity g hh.le _ hr]
  exact price ⟨hs,hx,ha.slow,ha.wide,hm⟩ ht hb hr (hy _ (by omega))

end Dyson.Pause
