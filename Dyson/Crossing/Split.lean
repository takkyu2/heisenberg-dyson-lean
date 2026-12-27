module
public import Dyson.Crossing.Outlet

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

def debitTime (μ : Mesh L) (m : ℕ) (a : Play L) := deviation μ a.2 (a.1.take m)

theorem split (μ : Mesh L) (B : Finset (Site L)) (hu : u.length = m)
    (hv : v.length = m) :
    deviation μ B (u++v) = deviation μ B u + deviation μ (travel B u) v -
      2*joint μ m (v++u,travel B u) := by
  have he : ((v++u).reverse.take m) = u.reverse := by
    rw [List.reverse_append];exact List.take_left' (by rw [List.length_reverse,hu])
  simp only [deviation,duration_join,sheet_join,splice_work,Energy.rear_back,travel_card,
    neg_dotProduct,joint,cross,he,List.take_left' hv]
  unfold wind dotProduct;ring

theorem half (μ : Mesh L) (m : ℕ) (B : Finset (Site L)) (hr : r.length = m+m) :
    deviation μ B r = debitTime μ m (r,B)+debitTime μ m (Rotation.spin m (r,B)) -
      2*joint μ m (Rotation.spin m (r,B)) := by
  have hu : (r.take m).length = m := by simp [hr]
  have hv : (r.drop m).length = m := by simp [hr]
  have he := split μ B hu hv;rw [List.take_append_drop] at he
  simp only [debitTime,Rotation.spin,List.take_left' hv];exact he

def full (g : Grid L s) (hh : 0 ≤ h) :=
  g.lot hh (fun a => deviation g.p a.2 a.1)/Gas.vol L

theorem mid (g : Grid L s) (hh : 0 ≤ h) :
    full g hh = 2*Truncate.workShift g hh-2*seam g hh g.n := by
  have he : g.lot hh (fun a => deviation g.p a.2 a.1) =
      g.lot hh (fun a => debitTime g.p g.n a + debitTime g.p g.n (Rotation.spin g.n a) -
        2*joint g.p g.n (Rotation.spin g.n a)) :=
    Pause.team_congr g.p _ hh fun r hr B _ => half g.p _ B hr
  rw [full,he,Avg.sub,Avg.add,Avg.scale,Grid.lot,
    Rotation.exchange g.p g.n g.n hh (debitTime g.p g.n),
    Rotation.exchange g.p g.n g.n hh (joint g.p g.n)]
  unfold Truncate.workShift seam Grid.lot debitTime;ring

theorem fullEst :
    ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s,
      |full g hh.le-4*money g.p g.n s (exp (-h)) (periods s)| ≤
        2*s^(-(33/20):ℝ)+2*s^(-(161/100):ℝ) := by
  filter_upwards [M5,Truncate.M3] with s hx hy h hh
  filter_upwards [hx h hh,hy h hh] with k hk ht
  filter_upwards [hk,ht] with g ha hb
  rw [mid];have he := ha g.n le_rfl (Nat.le_add_right ..)
  apply abs_le.mpr;constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

end Dyson.Crossing
