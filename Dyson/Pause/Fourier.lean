module
public import Dyson.Pause.Initial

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

def block (μ : Mesh L) (n : ℕ) (s ρ : ℝ) (f : Family L) :=
  pick L fun i => μ.run n fun r => f i r*heat (ρ*s-s/2) (disp r i)

theorem transform (μ : Mesh L) (n : ℕ) (s ρ : ℝ) (f : Family L) :
    Integrates s ρ (char μ n f) (block μ n s ρ f) := by
  have hy := Integrates.sum univ (fun i k => μ.run n (fun r => f i r*mode (disp r i) k))
    (fun i => μ.run n (fun r => f i r*heat (ρ*s-s/2) (disp r i)))
    (fun i => Integrates.run μ n (fun r k => f i r*mode (disp r i) k)
      (fun r => f i r*heat (ρ*s-s/2) (disp r i)) (fun r =>
        (Integrates.mode_heat s ρ (disp r i)).scale (f i r)))
  unfold char
  simpa only [block,pick_eq,div_eq_inv_mul] using hy.scale (Gas.vol L)⁻¹

theorem block_bound (μ : Mesh L) (hf : short m f₀) (hc : 0 ≤ C) (ho : Observable C f₀)
    (he : |pick L (fun i => μ.run m (f₀ i))| ≤ ε) (hm : m ≤ n) (hs : 0 < s) (hr : 1 ≤ ρ) :
    |block μ n s ρ f₀| ≤ (ε+C*(2*m*μ.d)*(4/s))*heat (ρ*(s/4)) 0 := by
  have ht := transform μ n s ρ f₀
  rw [← ht.2,Collision.charge,heat,Cubic.fourier,← mean_scale]
  simp only [mode_zero,one_mul]
  have hx := ht.1
  apply mean_abs (intCube (by fun_prop)) (intCube (by fun_prop))
  refine Eventually.of_forall fun k => ?_
  have hd := μ.hd
  have hv : 0 < ρ := by linarith
  have hu := smoothing (mul_pos hv hs) (show s/2 ≤ ρ*s/2 by nlinarith) k
  have hb : 4/(ρ*s) ≤ 4/s := by gcongr;nlinarith
  rw [abs_mul,abs_of_nonneg (spec_nn ..),mul_comm]
  apply (mul_le_mul_of_nonneg_right (control μ hf hc ho he hm k) (spec_nn ..)).trans
  rw [add_mul,add_mul,← mul_assoc C, mul_assoc (C * _),mul_assoc (C * _)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (spectral_mono (by nlinarith) _) ((abs_nonneg _).trans he)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc]
  exact hu.1.trans (mul_le_mul_of_nonneg_right hb (spec_nn ..))

def cooling (s : ℝ) := Bloch.coldSum / (s/4)^(3/2:ℝ)

theorem cooling_size : Size (-(3/2)) cooling := by
  have h1 := (Size.const (Bloch.coldSum * (4:ℝ)^(3/2:ℝ))).div (3/2)
  apply (h1.weaken (by norm_num : (0:ℝ)-3/2 ≤ -(3/2))).congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [cooling,Real.div_rpow hs.le (by norm_num),div_div_eq_mul_div]

theorem short_price {g : Grid L s} (hf : short m f₀) (hc : 0 ≤ C) (ho : Observable C f₀)
    (he : |pick L (fun i => g.p.run m (f₀ i))| ≤ ε)
    (hm : m ≤ g.n) (hs : 4 ≤ s) (hh : 0 ≤ h) :
    |Stride.paired g h f₀| ≤ (ε+C*(2*m*g.p.d)*(4/s))*cooling s := by
  have hd := g.p.hd
  have h0 : 0 ≤ ε := (abs_nonneg _).trans he
  have ht := g.time
  have hu := Bloch.free_summable (show 1 ≤ s/4 by linarith)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hx := hu.sum_le_tsum (range (periods s)) (fun _ _ =>
    mul_nonneg (by positivity) (Thermal.heat_origin_nonneg _))
  have hy := hx.trans (Bloch.returns_le (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (by positivity :
    0 ≤ ε+C*(2*m*g.p.d)*(4/s)))
  change |pick L (fun i => g.p.run g.n fun r => reference s (exp (-h)) (periods s) i r*f₀ i r)| ≤ _
  simp only [reference,Finset.sum_mul,mul_assoc,Avg.sum,Avg.scale,Finset.mul_sum,one_pow,one_mul]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ exp (-h)^(j+1))]
  apply (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))).trans
  simp_rw [mul_comm (heat ..)]
  simpa only [block,mul_assoc] using block_bound g.p hf hc ho he hm ht (ρ:=(j:ℝ)+1) (by simp)

end Dyson.Pause
