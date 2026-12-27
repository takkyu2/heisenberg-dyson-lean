module
public import Dyson.Calm.Penalize

@[expose] public section
noncomputable section
namespace Dyson.Calm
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

theorem top_next (μ : Mesh L) (h : UnitForm α) (hr : |ρ| ≤ 1) (c : Tick L)
    (x : Site L) (r : Story L) :
    top μ α ρ x (c::r) ≤ strike c x + 6*μ.d + exp (pay μ α ρ x c)*top μ α ρ (swap c x) r := by
  rw [top]
  exact max_le (by linarith only [le_mul_of_one_le_right (exp_pos (pay μ α ρ x c)).le (top_ge μ α ρ (swap c x) r),(fluct μ x h hr c).1])
    (le_add_of_nonneg_left (add_nonneg (Cuts.strike_nn ..) (mul_nonneg (by norm_num) μ.nn)))

theorem scan_next (μ : Mesh L) (h : UnitForm α) (hr : |ρ| ≤ 1) (c : Tick L)
    (x : Site L) (r : Story L) :
    scan μ α ρ x (c::r) ≤ scan μ α ρ (swap c x) r + (2*strike c x)*top μ α ρ (swap c x) r := by
  have hu := top_ge μ α ρ (swap c x) r
  have hp := scan_ge μ α ρ (swap c x) r
  have he := le_add_of_nonneg_right (a:=scan μ α ρ (swap c x) r)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Cuts.strike_nn c x)) (zero_le_one.trans hu))
  rw [scan,top]
  exact max_le he (max_le ((hu.trans hp).trans he) (by
    linarith only [hp,mul_le_mul_of_nonneg_right (fluct μ x h hr c).2 (zero_le_one.trans hu)]))

theorem top_bound (μ : Mesh L) (h : UnitForm α) (hr : |ρ| ≤ 1) (x : Site L) (n : ℕ) :
    μ.run n (top μ α ρ x) ≤ 1+12*(n*μ.d) := by
  induction n generalizing x with
  | zero => simp [top]
  | succ n ih =>
    have hd := μ.hd
    rw [Mesh.front]
    apply le_trans (b:=μ.atom (fun c => strike c x + 6*μ.d +
        exp (pay μ α ρ x c)*(1+12*(n*μ.d))))
    · apply Avg.mono;intro c
      apply ((μ.run n).mono (top_next μ h hr c x)).trans
      rw [Avg.add,Avg.const,Avg.scale]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le) _
    rw [Avg.add,Avg.add,Avg.const,Avg.mul,count_strike,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right (mgf μ x h hr)
      (show 0 ≤ 1+12*(n*μ.d) by positivity)]

theorem scan_bound (μ : Mesh L) (h : UnitForm α) (hr : |ρ| ≤ 1) (x : Site L) (n : ℕ) :
    μ.run n (scan μ α ρ x) ≤ (1+12*(n*μ.d))^2 := by
  induction n generalizing x with
  | zero => simp [scan]
  | succ n ih =>
    have hd := μ.hd
    rw [Mesh.front]
    apply le_trans (b:=μ.atom (fun c => (1+12*(n*μ.d))^2 + 2*strike c x*(1+12*(n*μ.d))))
    · apply Avg.mono;intro c
      apply ((μ.run n).mono (scan_next μ h hr c x)).trans
      rw [Avg.add,Avg.scale]
      exact add_le_add (ih _) (mul_le_mul_of_nonneg_left (top_bound μ h hr _ n)
        (mul_nonneg (by norm_num) (Cuts.strike_nn ..)))
    rw [Avg.add,Avg.const,Avg.mul,Avg.scale,count_strike,Nat.cast_succ]
    linarith only [show 0 ≤ 12*μ.d*(1+12*(n*μ.d)) by positivity,sq_nonneg μ.d]

theorem interval (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (x : Site L) (r w : Story L) :
    exp (ρ*α (disp r x)-6*ρ^2*duration μ r) ≤ top μ α ρ x (r++w) := by
  induction r generalizing x with
  | nil => simpa [disp] using top_ge μ α ρ x w
  | cons c r ih =>
    rw [List.cons_append,top,disp,map_add,
      show duration μ (c::r) = μ.d + duration μ r from (duration_join μ [c] r).trans
        (by rw [Cuts.duration_tick])]
    apply le_max_of_le_right
    rw [show ρ*(α (inc c x)+α (disp r (swap c x)))-6*ρ^2*(μ.d+duration μ r) =
      pay μ α ρ x c + (ρ*α (disp r (swap c x))-6*ρ^2*duration μ r) by unfold pay;ring,exp_add]
    exact mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le

theorem scan_le (μ : Mesh L) (α : Cubic.Site →+ ℝ) (ρ : ℝ) (x : Site L) (a r b : Story L) :
    exp (ρ*α (disp r (dest a x))-6*ρ^2*duration μ r) ≤ scan μ α ρ x (a++r++b) := by
  induction a generalizing x with
  | nil => simpa [dest] using (interval μ α ρ x r b).trans (scan_ge ..)
  | cons c a ih =>
    rw [dest,Equiv.Perm.mul_apply,List.cons_append,List.cons_append,scan]
    exact le_max_of_le_left (ih _)

end Dyson.Calm
