module
public import Dyson.Truncate.Tag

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

def short (m : ℕ) (f : Family L) := ∀ i r, f i r = f i (r.take m)

theorem shifted (μ : Mesh L) (m : ℕ) (k : Wave) (p : Cubic.Site) (i : Site L) :
    μ.run m (fun r => mode (p+disp r i) k) = dampStep μ.d k ^ m * mode p k := by
  induction m with
  | zero => simp [disp]
  | succ m ih =>
    rw [Mesh.back]
    simp only [Gas.tail_disp,← add_assoc,Mesh.cosine,Avg.scale,ih,pow_succ',mul_assoc]

theorem shift_test (μ : Mesh L) (hf : short m f₀) (i : Site L) (n : ℕ) (k : Wave) :
    μ.run (m+n) (fun r => f₀ i r*mode (disp r i) k) =
    dampStep μ.d k ^ n * μ.run m (fun r => f₀ i r*mode (disp r i) k) := by
  rw [Mesh.join,← Avg.scale]
  apply Truncate.run_eq;intro r hr
  have he (w : Story L) : f₀ i (r++w) = f₀ i r := by
    rw [hf i (r++w),← hr,List.take_left]
  simp only [he,disp_join,Avg.scale,shifted];ring

theorem discount_test (μ : Mesh L) (hc : 0 ≤ C) (ho : Observable C f₀) (i : Site L)
    (m : ℕ) (k : Wave) :
    |μ.run m (fun r => f₀ i r*mode (disp r i) k) - μ.run m (f₀ i)| ≤
      C*(2*m*μ.d*Cubic.D k) := by
  apply (Avg.difference ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (discount μ.nn μ.hs m k) hc)
  rw [← μ.disp_average m k i,← (μ.run m).const 1,← Avg.sub,← Avg.scale]
  apply Avg.mono;intro r
  have ht := (abs_le.mp (mode_abs (disp r i) k)).2
  rw [← mul_sub_one,abs_mul,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub]
  exact mul_le_mul_of_nonneg_right (ho.size ..) (sub_nonneg.mpr ht)

def char (μ : Mesh L) (n : ℕ) (f : Family L) (k : Wave) :=
  pick L fun i => μ.run n fun r => f i r*mode (disp r i) k

theorem control (μ : Mesh L) (hf : short m f₀) (hc : 0 ≤ C) (ho : Observable C f₀)
    (he : |pick L (fun i => μ.run m (f₀ i))| ≤ ε) (hm : m ≤ n) (k : Wave) :
    |char μ n f₀ k| ≤ ε + C*(2*m*μ.d*Cubic.D k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [char,shift_test μ hf,Avg.scale,abs_mul]
  have ha := Collision.alpha μ.nn μ.hs k
  rw [abs_of_nonneg (pow_nonneg ha.1 n)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.1 ha.2)).trans
  have hd := ((pick L).difference _ _).trans ((pick L).le (fun i => discount_test μ hc ho i m k))
  linarith only [hd,he,abs_sub_abs_le_abs_sub
    (pick L (fun i => μ.run m fun r => f₀ i r*mode (disp r i) k))
    (pick L fun i => μ.run m (f₀ i))]

end Dyson.Pause
