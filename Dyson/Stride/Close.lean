module
public import Dyson.Stride.Expense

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

open Dyson.Influx (periods capacity reference returns)

def spent := errorPrice+2*Influx.tailPrice+4*shortPrice+budget+4

theorem spent_pos : 0 < spent := by
  have h₁ := error_pos
  have h₂ := Influx.tail_pos
  have h₃ := short_pos
  have h₄ := budget_pos
  unfold spent;positivity

def payback (g : Grid L s) (hh : 0 ≤ h) (f : Family L) :=
  sample g hh (fun a => Information.mark a*half g f a)

def paired (g : Grid L s) (h : ℝ) (f : Family L) :=
  prior g (fun a => plain (reference s (exp (-h)) (periods s)) a * plain f a)

def Close (g : Grid L s) (hh : 0 ≤ h) := ∀ f : Family L, Observable 1 f →
    |payback g hh f - 2*paired g h f| ≤ spent / s^(9/4:ℝ)

theorem D13 : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h, ∀ᶠ k in atTop,
    ∀ᶠ g in fine (side k) s, Close g hh.le := by
  filter_upwards [D12_lower,rate_cost,eventually_enough] with s hx hy H h hh
  have hs := H.1
  have ht : 1 ≤ s := by linarith
  have hz := Labels.range hh.le
  let J := periods s
  let ε := 1/s^(9/4:ℝ)
  have hp : 0 < ε := by unfold ε;positivity
  filter_upwards [hx h hh,hy h hh] with k hk hk'
  have h₀ := Metric.tendsto_nhds.mp (Influx.reference_limit (side k) s hz J) ε hp
  have h₁ := (tiny (side k) s).eventually_le_const
    (show 0 < 1/s^(3/2:ℝ) by positivity)
  filter_upwards [hk,hk',h₀,h₁,matches_limit (side k) s hh hp] with g hd ha hb hc hm
  intro f hf
  apply (D13_reduce hm (tune hs) (Influx.capacity_pos g.time)
    (Influx.reference_test (by linarith : 2 ≤ s) hz J) hf).trans
  have hw := allowance g (H.load hh.le (ha hh.le)) hc
  rw [Real.dist_eq] at hb
  have hu := (ha hh.le).trans (Bloch.slower error_pos.le ht (by norm_num : (9:ℝ)/4 ≤ 66/25))
  have hv := (Influx.tails ht hz).1.trans
    (Bloch.slower3 Influx.tail_pos.le ht (by norm_num : (9:ℝ)/4 ≤ 3))
  unfold Information.loss spent
  simp only [add_div,mul_div_assoc (2:ℝ),mul_div_assoc (4:ℝ)]
  unfold J ε at *
  rw [show (4:ℝ)/s^(9/4:ℝ) = 4*(1/s^(9/4:ℝ)) by ring]
  linarith only [hd,hw,(abs_le.mp hu).2,(abs_le.mp hv).2,(abs_lt.mp hb).1]

theorem Close.scaled {g₀ : Grid L s} (hc : Close g₀ hh) {f : Family L}
    (hp : 0 < C) (hf : Observable C f) :
    |payback g₀ hh f - 2*paired g₀ h f| ≤ C*(spent/s^(9/4:ℝ)) := by
  let y i r := f i r/C
  have he : Observable 1 y := by
    refine ⟨fun i r => ?_,fun i B hi r => by simp only [y,hf.tracks i B hi r]⟩
    rw [show y i r = f i r/C from rfl,abs_div,abs_of_pos hp]
    exact div_le_one_of_le₀ (hf.size ..) hp.le
  have h₀ := hc y he
  simp only [payback,paired,y,half,plain,← mul_div_assoc,Avg.div,← sub_div,abs_div,
    abs_of_pos hp,div_le_iff₀ hp] at h₀
  rw [mul_comm C]
  exact h₀

end Dyson.Stride
