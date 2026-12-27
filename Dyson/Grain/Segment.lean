module
public import Dyson.Grain.Test

@[expose] public section
noncomputable section
namespace Dyson.Grain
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

def axial (p : Cubic.Site) : ℝ := p.1
def increment (c : Tick L) (i : Site L) := axial (inc c i)
def gain (r : Story L) (x : Site L) := axial (disp r x)

theorem axial_abs (p : Cubic.Site) : |axial p| ≤ rad p := bound_coord p 0

theorem gain_join (x : Site L) (r w : Story L) :
    gain (r++w) x = gain r x + gain w (dest r x) := by
  simp [gain,disp_join,axial]

theorem gain_cons (x : Site L) (c : Tick L) (r : Story L) :
    gain (c::r) x = increment c x + gain r (swap c x) := by
  simp [gain,disp,axial,increment]

theorem gain_reverse (r : Story L) (x : Site L) :
    gain r.reverse (dest r x) = -gain r x := by simp [gain,disp_reverse,axial]

theorem gain_abs (h : Envelope μ x r K) : |gain r x| ≤ K*√(1+duration μ r) :=
  (axial_abs _).trans h.full

theorem increment_unit (hL : 3 ≤ L) (c : Tick L) (i : Site L) :
    |increment c i| ≤ 1 := (axial_abs _).trans (rad_inc hL c i)

theorem increment_le (hL : 3 ≤ L) (c : Tick L) (i : Site L) :
    |increment c i| ≤ strike c i := by
  rcases Channel.idle_if c i with hz|hz
  · simpa only [increment,hz,axial,Prod.fst_zero,Int.cast_zero,abs_zero] using
      Cuts.strike_nn c i
  exact (increment_unit hL ..).trans hz

theorem gain_sum (x : Site L) (r : Story L) :
    cuts r (fun a c _ => increment c (dest a x)) = gain r x := by
  induction r generalizing x with
  | nil => simp [gain,disp,axial]
  | cons c r ih =>
    simp only [cuts,dest,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,gain_cons,ih]

theorem tag_count (h : Grouped μ B r K) (hx : x ∈ B) :
    jumps x r ≤ K*(1+duration μ r) := by
  have he := (h.regular {x} (singleton_subset_iff.mpr hx)).sum
  rw [Cuts.tally_eq,sum_singleton] at he
  linarith only [he,Cuts.jumps_nn x r,show 0 ≤
    6*duration μ r*(({x} : Finset (Site L)).card:ℝ) from
    mul_nonneg (mul_nonneg (by norm_num) (duration_nn ..)) (Nat.cast_nonneg _)]

def mark (μ : Mesh L) (r w : Story L) (i x : Site L) :=
  cuts w fun a c _ => P μ (r++a).length i (dest a x)*increment c (dest a x)

theorem mark_join (μ : Mesh L) (r u v : Story L) (i x : Site L) :
    mark μ r (u++v) i x = mark μ r u i x + mark μ (r++u) v i (dest u x) := by
  simp only [mark,Cuts.join,dest_join,Equiv.Perm.mul_apply,List.append_assoc]

def defect (μ : Mesh L) (r w : Story L) (i x : Site L) :=
  mark μ r w i x - P μ r.length i x * gain w x

theorem defect_join (μ : Mesh L) (r u v : Story L) (i x : Site L) :
    defect μ r (u++v) i x = defect μ r u i x + defect μ (r++u) v i (dest u x) +
      (P μ (r++u).length i (dest u x) - P μ r.length i x)*gain v (dest u x) := by
  unfold defect;rw [mark_join,gain_join];ring

theorem defect_base (g : Regular μ B r K) (h : Grouped μ D w K)
    (hx : x ∈ D) (i : Site L) :
    |defect μ r w i x| ≤ (9+K)*√(1+duration μ w)*grade K (duration μ r) * jumps x w := by
  rw [defect,mark,← gain_sum,Cuts.jumps,← Cuts.scale,← Cuts.scale,← Cuts.sub]
  apply Cuts.bound; intro a c b he
  rw [← sub_mul,abs_mul]
  have hp := h.paths x hx
  rw [he] at hp
  have ht := variation g i x hp.left
  refine mul_le_mul (ht.trans ?_) (increment_le μ.wide ..) (abs_nonneg _)
    (by have := h.nn;have := grade_pos h.nn (duration_nn μ r)
        have := duration_nn μ w;positivity)
  have := grade_pos h.nn (duration_nn μ r)
  have := h.nn
  rw [he,duration_join]
  have := duration_nn μ (c::b)
  gcongr
  linarith

end Dyson.Grain
