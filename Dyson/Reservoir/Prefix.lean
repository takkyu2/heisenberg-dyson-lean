module
public import Dyson.Reservoir.Purse

@[expose] public section
noncomputable section
namespace Dyson.Reservoir
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open Dyson.Flood
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}

def history (μ : Mesh L) (K : ℝ) (r : Story L) (b : Site L → ℝ) :=
  r.foldl (credit μ K) b

def past (μ : Mesh L) (K : ℝ) (k : ℕ) (r : Story L) := history μ K (r.take k) 0
def now (k : ℕ) (r : Story L) := (r.drop k).headD none

theorem hist (μ : Mesh L) (hK : 0 ≤ K) (r : Story L) (hb : Range K b₂) :
    Range K (history μ K r b₂) := by
  induction r generalizing b₂ with
  | nil => exact hb
  | cons c r ih => exact ih (credit_range _ hK _ _)

theorem past_range (μ : Mesh L) (hK : 0 ≤ K) (k : ℕ) (r : Story L) :
    Range K (past μ K k r) := hist μ hK _ (fun _ => ⟨le_refl _,hK⟩)

theorem past_step (μ : Mesh L) (K : ℝ) (hk : j < r.length) :
    past μ K (j+1) r = credit μ K (past μ K j r) (now j r) := by
  unfold past history now
  obtain ⟨c,w,hc⟩ : ∃ c w, r.drop j = c::w := by
    cases he : r.drop j with
    | nil =>
      have := congrArg List.length he;rw [List.length_drop,List.length_nil] at this;omega
    | cons c w => exact ⟨c,w,rfl⟩
  have he : r.take (j+1) = r.take j ++ [c] := by
    rw [List.take_add,hc];rfl
  rw [he,hc];simp

theorem spent (hμ : Slow μ) (hh : 0 ≤ h) (hk : j < n) (K : ℝ) :
    paintLaw μ n h (fun r => purse (past μ K j r) (now j r)) ≤
      48*μ.d * paintLaw μ n h (fun r => money (past μ K j r)) := by
  change μ.run n (fun r => Screen.density h r * purse (past μ K j r) (now j r)) / total μ n h ≤
    48*μ.d*(μ.run n (fun r => Screen.density h r * money (past μ K j r)) / total μ n h)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  obtain ⟨m,rfl⟩ := show ∃ m, n = j+(m+1) from ⟨n-j-1, by omega⟩
  rw [Mesh.join,Mesh.join,← Avg.scale]
  apply μ.compare; intro r hr
  rw [Mesh.front,Mesh.front,μ.swap,μ.swap,← Avg.scale]
  apply μ.compare;intro w _
  simp only [now,past,← hr,List.drop_left,List.take_left,List.headD_cons]
  exact cost hμ hh r w _

end Dyson.Reservoir
