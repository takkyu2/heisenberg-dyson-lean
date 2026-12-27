module
public import Dyson.Pause.Scale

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

def slight (s : ℝ) (R : ℕ) := population R * (clipAt s * spinCost s)

theorem slight_fast : Fast (fun s => slight s (inner s)) :=
  pop_order.mul_fast (clip_size.mul_fast spin_fast)

theorem second_mean (hf : Fine μ s) (ht : n*μ.d ≤ s)
    (hb : Redraw.billAt μ n 1 ≤ dust s) (x : Site L) (R : ℕ) (u : Story L) :
    |μ.run n (fun v => both μ s R x u v)| ≤ slight s R := by
  have hv := clip_pos s
  have he := (abs_nonneg _).trans (side_mean hf ht hb x x)
  simp only [both,Avg.sum,Avg.scale]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (room x R)
    (by positivity : 0 ≤ clipAt s * spinCost s))
  rw [← nsmul_eq_mul,← sum_const];apply sum_le_sum;intro y _
  rw [abs_mul]
  exact mul_le_mul (side_le ..) (side_mean hf ht hb x y) (abs_nonneg _) hv.le

theorem at_pair (μ : Mesh L) (s : ℝ) (R n : ℕ) (i : Site L) (hu : u.length = n)
    (hv : v.length = n) : pivot μ s R n i (u++v) = both μ s R (dest u i) u.reverse v := by
  have he : (u++v).length = n+n := by simp [hu,hv]
  simp only [pivot,List.take_of_length_le he.le]
  simp only [← hu,List.take_left,List.drop_left]

theorem pivot_mean (hf : Fine μ s) (ht : n*μ.d ≤ s)
    (hb : Redraw.billAt μ n 1 ≤ dust s) (R : ℕ) :
    |pick L (fun i => μ.run (n+n) (pivot μ s R n i))| ≤ slight s R := by
  apply (Avg.abs_le ..).trans;apply Avg.le;intro i
  rw [Mesh.join];apply (Avg.abs_le ..).trans
  rw [← (μ.run n).const (slight s R)]
  apply Mesh.compare;intro u hu
  have hh := Truncate.run_eq μ n (fun v hv => at_pair μ s R n i hu hv)
  rw [hh];exact second_mean hf ht hb ..

end Dyson.Pause
