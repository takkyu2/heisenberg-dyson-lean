module
public import Dyson.Distant.Remote
public import Dyson.Core.Shelves.Mean

@[expose] public section
noncomputable section
namespace Dyson.Distant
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

open Channel

def root (μ : Mesh L) (ρ : ℝ) (B : Finset (Site L)) (r : Story L) (i : Site L) :=
  √(value μ ρ B r i)

theorem root_ge (hρ : 0 ≤ ρ) (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    1 ≤ root μ ρ B r i := by
  simpa only [sqrt_one,root] using Real.sqrt_le_sqrt (value_ge hρ μ B r i)

theorem small (h : Mild K ρ) (g : Regular μ B r K) (hi : i ∉ B) :
    root μ ρ B r i ≤ 2 := by
  unfold root;exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.small g hi]⟩)

theorem square_step (h : UnitForm α) (hL : 3 ≤ L) (hρ : 0 ≤ ρ) (hρ' : 2*ρ ≤ 1)
    (c : Tick L) (i : Site L) :
    exp (ρ*α (inc c i))^2 ≤ 1 + 2*ρ*α (inc c i) + 4*ρ^2*strike c i := by
  rcases idle_if c i with he|he
  · rw [he,map_zero,mul_zero,mul_zero,exp_zero,one_pow,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Cuts.strike_nn ..))
  have hz : |2*ρ*α (inc c i)| ≤ 2*ρ := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*ρ by positivity)]
    exact mul_le_of_le_one_right (by positivity) (h.steps hL ..)
  have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hz.trans hρ'))).2
  have hw := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hw
  rw [sq,← exp_add,show ρ*α (inc c i)+ρ*α (inc c i) = 2*ρ*α (inc c i) by ring]
  linarith only [hw,hx,le_mul_of_one_le_right (show 0 ≤ 4*ρ^2 by positivity) he]

theorem product (hs : 0 ≤ s) (ht : 0 ≤ t) (_hv : 1 ≤ C) (hc : C ≤ 7/5) :
    (1+t+5/2*s)*(C-4*s) ≤ (1+t)*C := by
  nlinarith [mul_nonneg hs ht,mul_le_mul_of_nonneg_right hc hs]

theorem root_step (h : UnitForm α) (g : Regular μ B (c::r) K)
    (hi : i ∉ B) (hρ : Mild K ρ) :
    μ.atom (fun e => exp (ρ*α (inc (repl B c e) i)) *
      root μ ρ (send B c) r (swap (repl B c e) i)) ≤
    exp (12*ρ^2*μ.d)*root μ ρ B (c::r) i := by
  have hp := hρ.1
  have ht : 10*ρ ≤ 1 := (le_mul_of_one_le_right (by positivity)
    (allowance_ge g.nn)).trans hρ.2.2
  have he := μ.atom.mono (fun e => square_step h μ.wide hp (by linarith only [ht])
    (repl B c e) i)
  rw [Avg.add,Avg.add,Avg.const,Avg.scale,Avg.scale] at he
  have hm := mul_le_mul_of_nonneg_left (mean_strike μ B c i)
    (show 0 ≤ 4*ρ^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (h.average μ B c i)).2
    (show 0 ≤ 2*ρ by positivity)
  have hs := mul_nonneg hp (source_nn μ B c i)
  have hχ : μ.atom (fun e => exp (ρ*α (inc (repl B c e) i))^2) ≤
      1+24*ρ^2*μ.d+5/2*(ρ*source μ B c i) := by
    linarith only [he,hm,hu,hs,mul_le_mul_of_nonneg_right ht hs]
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _))
  apply (Shelves.schwarz_sq ..).trans
  apply (mul_le_mul_of_nonneg_right hχ (Avg.ge _ (fun _ => sq_nonneg _))).trans
  have hz (D : Finset (Site L)) (w : Story L) (j : Site L) :
      root μ ρ D w j ^ 2 = value μ ρ D w j :=
    Real.sq_sqrt (zero_le_one.trans (value_ge hp ..))
  simp only [hz,value_act,mul_pow]
  have hv := value_ge hp μ B (c::r) i
  rw [mul_assoc (4:ℝ) ρ (source μ B c i)]
  apply (product hs (by have := μ.nn;positivity) hv
    (by linarith only [hρ.2.2,value_le hp g hi])).trans
  rw [Real.sq_sqrt (zero_le_one.trans hv)]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hv)
  rw [sq (exp _),← exp_add,show 12*ρ^2*μ.d+12*ρ^2*μ.d = 24*ρ^2*μ.d by ring,add_comm]
  exact add_one_le_exp _

end Dyson.Distant
