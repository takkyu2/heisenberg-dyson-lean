module
public import Dyson.Stride.Tab

@[expose] public section
noncomputable section
namespace Dyson.Stride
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
open Dyson.Reservoir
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
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

def slot (μ : Mesh L) (C K : ℝ) (a : Play L) (j m : ℕ) :=
  price μ C K (travel a.2 (a.1.take j)) (past μ K j a.1) (now j a.1) m

theorem tab_add (μ : Mesh L) (C K : ℝ) (B : SetL L) (b : Site L → ℝ)
    (r w : Story L) (m : ℕ) :
    tab μ C K B b (r++w) m =
      tab μ C K B b r (w.length+m) + tab μ C K (travel B r) (history μ K r b) w m := by
  induction r generalizing B b with
  | nil => simp [tab,history]
  | cons c r ih =>
    rw [List.cons_append,tab,join,List.length_append,ih,tab,join,travel_front,Nat.add_assoc,
      add_assoc]
    rfl

theorem tab_queue (μ : Mesh L) (C K : ℝ) (a : Play L) (hj : j ≤ a.1.length) (m : ℕ) :
    tab μ C K a.2 0 (a.1.take j) m =
      ∑ i ∈ range j, slot μ C K a i (j-1-i+m) := by
  induction j generalizing m with
  | zero => simp [tab]
  | succ j ih =>
    have he : a.1.take (j+1) = a.1.take j ++ [now j a.1] := by
      rw [List.take_add]
      have hn : a.1.drop j ≠ [] := by
        intro hh;have := congrArg List.length hh
        rw [List.length_drop,List.length_nil] at this;omega
      unfold now;cases hq : a.1.drop j with
      | nil => contradiction
      | cons => rfl
    rw [he,tab_add,ih (by omega),sum_range_succ]
    congr 1
    · apply sum_congr rfl;intro i hi;congr 1
      have := mem_range.mp hi;simp only [List.length_cons,List.length_nil];omega
    simp [slot,past,tab,join]

theorem expected_tick (hμ : Slow μ) (hh : 0 ≤ h) (hj : j < n) :
    paintLaw μ n h (fun r => addition μ (now j r)) ≤ 108*μ.d*vol L := by
  have he := spent hμ hh hj 0
  have hd := μ.hd
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (savings hμ hh le_rfl hj.le) (by positivity))
  have h₂ (r : Story L) : 2*Screen.bill (now j r) ≤ purse (past μ 0 j r) (now j r) := by
    have hu : past μ 0 j r = 0 := funext fun i =>
      le_antisymm (past_range μ le_rfl j r i).2 (past_range μ le_rfl j r i).1
    rw [hu];cases now j r <;> norm_num [purse,Screen.bill]
  have ht := (paintLaw μ n h).mono h₂
  have hv : (Fintype.card (Edge L):ℝ) = vol L*3 := by
    simp [Edge,vol,Fintype.card_prod]
  simp only [addition,Avg.add,Avg.const,Avg.scale,hv] at ht ⊢
  linarith only [ht,h₁]

end Dyson.Stride
