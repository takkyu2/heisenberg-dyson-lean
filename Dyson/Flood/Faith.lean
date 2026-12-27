module
public import Dyson.Flood.Match

@[expose] public section
noncomputable section
namespace Dyson.Flood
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
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}

def run (μ : Mesh L) (B : SetL L) (r w : Story L) (x : Site L) (j : ℕ) :=
  course μ (travel B r) w * (course μ (insert x B) r * course μ (travel B r) w)^j

theorem faithful (μ : Mesh L) (h : travel (travel B r) w = B) (x : Site L) (j : ℕ)
    (i : Site L) (hi : i ∉ travel B r) (k : Site L) :
    (finish μ B r w * (roundTrip μ B x r w)^j) i k = run μ B r w x j i k := by
  induction j generalizing i k with
  | zero => rw [run,pow_zero,pow_zero,mul_one,mul_one,finish,bare μ _ _ hi]
  | succ j ih =>
    rw [run,pow_succ',pow_succ',roundTrip,Matrix.mul_assoc,Matrix.mul_assoc
      (course μ (insert x B) r)]
    apply combine (D:=B) (B:=travel B r) _ _ _ i hi k
    · exact fun _ h₁ => bare μ _ w h₁
    · intro _ h₁ _ h₂;apply exits μ w h₁; rwa [h]
    intro u hu y
    exact combine (fun _ h₁ => extra μ _ r h₁ x) (fun _ h₁ _ h₂ => misses μ r h₁ h₂ x)
      ih _ hu _

theorem faithful_lower (μ : Mesh L) (h : travel (travel B r) w = B)
    (hz : z ∈ Set.Ico (0:ℝ) 1) (hx : x ∉ B) (J : ℕ) :
    ∑ j ∈ range J, z^(j+1)*run μ B r w x j (dest r x) x ≤ toll μ B x z r w := by
  apply le_of_eq_of_le _ (toll_lower hz μ B hx r w J)
  exact sum_congr rfl fun j _ => by rw [faithful μ h _ j _ (by simpa using hx)]

end Dyson.Flood
