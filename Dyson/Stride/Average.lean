module
public import Dyson.Stride.Slots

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

variable {g₀ : Grid L s}

theorem marginal (g : Grid L s) (hh : 0 ≤ h) (f : Story L → ℝ) :
    g.lot hh (fun a => f a.1) = paintLaw g.p (g.n+g.n) h f := by
  rw [Grid.lot,play_eq];simp only [Labels.draw_const];rfl

theorem census_lot (g : Grid L s) (hh : 0 ≤ h) :
    g.lot hh (fun a => census a.2) = vol L * load g.p (g.n+g.n) hh := by
  rw [load,mul_div_cancel₀ _ (vol_pos _).ne'];rfl

theorem base_lot (g : Grid L s) (hh : 0 ≤ h) (hμ : Slow g.p) (hj : j < g.n+g.n) :
    g.lot hh (fun a => Flood.base g.p (travel a.2 (a.1.take j)) (now j a.1)) ≤
      30*g.p.d*vol L * load g.p (g.n+g.n) hh := by
  have he : g.lot hh (fun a => occ (now j a.1) (travel a.2 (a.1.take j))) ≤
      12*g.p.d*(vol L*load g.p (g.n+g.n) hh) := by
    apply le_trans _ (Rotation.each g hh hμ hj.le)
    apply play_mono
    intro r hr B _
    have hn : r.drop j ≠ [] := by
      intro hq;have := congrArg List.length hq
      rw [List.length_drop,List.length_nil] at this;omega
    simp only [touch,Rotation.spin,now]
    cases hq : r.drop j with
    | nil => contradiction
    | cons => exact le_rfl
  have hc (a : Play L) : census (travel a.2 (a.1.take j)) = census a.2 := by
    rw [census_eq,travel_card,census_eq]
  simp only [Flood.base,hc,Avg.add,Avg.scale,census_lot]
  linarith only [he]

def fuel (μ : Mesh L) (p K : ℝ) (m : ℕ) :=
  400*vol L*p*(μ.d*shade μ m) + 7000*vol L*p*exp (-K)*μ.d

theorem expected (g : Grid L s) (hμ : Slow g.p) (hK : 0 ≤ K) (hp : C ≤ ρ)
    (hc : 0 ≤ C) (hl : load g.p (g.n+g.n) hh ≤ ρ) (hj : j < g.n+g.n) (m : ℕ) :
    g.lot hh (fun a => slot g.p C K a j m) ≤ fuel g.p ρ K m := by
  have hd := g.p.hd
  have hv := vol_pos L
  have hp' := hc.trans hp
  have hm := shade_nn g.p m
  have hb := (base_lot g hh hμ hj).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))
  have ht := (expected_tick hμ hh hj)
  have hu := cost_le hμ hh hK hj
  simp only [slot,price,Avg.add,Avg.scale]
  rw [marginal g hh (fun r => addition g.p (now j r)),
    marginal g hh (fun r => tollAt K (past g.p K j r) (now j r))]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left ht hc).trans (mul_le_mul_of_nonneg_right hp (by positivity)))
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity))
    ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*C)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤2))
        (by positivity))))
  unfold fuel
  linarith only [show 0 ≤ vol L*ρ*(g.p.d*shade g.p m) by positivity,
    show 0 ≤ vol L*ρ*exp (-K)*g.p.d by positivity]

end Dyson.Stride
