module
public import Dyson.Stride.Overlap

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

theorem pair_bound (g : Grid L s) (hh : 0 ≤ h) (j : ℕ) (O Q : Scheme L)
    (he : (2*j+1)*g.n = n+m)
    (hc : cap (P g.p n) C) (hd : cap (P g.p m) C)
    (ho : ∀ a x, Submarkov (O a x)) (hq : ∀ a x, Submarkov (Q a x))
    (h : ∀ a, onGrid g a → ∀ x, trip g j a x =
      O a x * (Q (invert g a) (label g a x))ᵀ) :
    miss g hh j ≤ C * (error g hh (label g) O n + error g hh (label g) Q m) := by
  simp only [miss,error,sail_at_eq]
  conv => rhs;arg 2;arg 2;rw [← invert_avg]
  rw [← Avg.add,← Avg.scale]
  apply play_mono
  intro r hr B hb
  have ha : onGrid g (r,B) := ⟨hr,hb⟩
  rw [← ha.reprice,he]
  simp only [h _ ha]
  exact intersection g.p (O (r,B)) (fun x => Q (invert g (r,B)) (label g (r,B) x))
    hc hd (ho _) (fun _ => hq ..) (label g (r,B)) 1

theorem peak_mono (ht : 0 < t) (hs : t ≤ s) :
    peak s ≤ peak t := by
  have := Bloch.coldHeat_pos
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul hs (sqrt_le_sqrt hs) (sqrt_nonneg _) (by linarith)

theorem combine (hs : 0 < s) (ht : 0 < t) (hr : ((j:ℝ)+1)*s/4 ≤ t)
    (hp : 0 ≤ ρ) {a₁ a₂ : ℝ} (hm : ε ≤ peak t*(a₁+a₂))
    (h₁ : a₁ ≤ 400000*vol L*ρ*√t) (h₂ : a₂ ≤ 400000*vol L*ρ*√t) :
    ε ≤ (4000000*(Bloch.coldHeat+1))*vol L*ρ/(((j:ℝ)+1)*s) := by
  have hv := vol_pos L
  have hn := Bloch.coldHeat_pos
  have he := hm.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (positive_peak t ht).le)
  have hr' : 0 < ((j:ℝ)+1)*s := by positivity
  apply he.trans
  apply le_trans (b:=800000*(Bloch.coldHeat+1)*vol L*ρ/t)
  · exact le_of_eq (by unfold peak;field_simp;ring)
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hr)
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hr'.le
  linarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ Bloch.coldHeat+1) hv.le) hp]

end Dyson.Stride
