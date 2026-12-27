module
public import Dyson.Screen.Team
public import Dyson.Screen.Jet

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

open Dyson.Core.Layer (phase pin_pos)
open Dyson.Core.HalfPlane (pinZ)
open Dyson.Core.Vector (rev)

namespace Grid
variable (g : Grid L s)
def lot (hh : 0 ≤ h) := team g.p (g.n+g.n) hh
def answer (hh : 0 ≤ h) :=
  g.lot hh (fun a => gain (exp (-h)) (sheet g.p a.2 a.1)) / vol L

theorem total_limit (L : ℕ) [NeZero L] (s h : ℝ) :
    Tendsto (fun g : Grid L s => total g.p (g.n+g.n) h) (fine L s) (𝓝 (pinZ L s h ∅)) := by
  simpa only [Layer.sum_phase,HalfPlane.pinZ] using! transfer (L:=L) s (phase h)

theorem bank_limit (L : ℕ) [NeZero L] (s : ℝ) (hh : 0 < h) :
    Tendsto (fun g : Grid L s => g.p.run (g.n+g.n) (bank g.p (exp (-h))))
      (fine L s) (𝓝 (extract 2 (rev (field (Site L) h)) (evolution L s) / offset (Site L) h)) := by
  have hz : exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith)⟩
  obtain ⟨C,hC,hb⟩ := bank_bound (L:=L) hz s
  let f (r : Story L) := 4*Pin.X2 (dest r) (exp (-h)) (Arc.d (roll r))
  have ht : Tendsto (fun g : Grid L s => g.p.run (g.n+g.n) f) (fine L s)
      (𝓝 (extract 2 (rev (field (Site L) h)) (evolution L s) / offset (Site L) h)) := by
    refine ((jet_limit L s 2 (rev (field (Site L) h))).div_const _).congr' ?_
    filter_upwards with x
    simp only [f,obs_extract,obs_X,roll_perm,Avg.scale]
    rw [mul_div_cancel_left₀ _ (show offset (Site L) h ≠ 0 from (exp_pos _).ne')]
  have h₁ : Tendsto (fun g : Grid L s =>
      g.p.run (g.n+g.n) (bank g.p (exp (-h))) - g.p.run (g.n+g.n) f)
      (fine L s) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun g => hb g.p _ g.length)
      (by simpa using (vanishes L s).const_mul C)
  simpa using h₁.add ht

/-- The field is on the seam. The energy counts both orientations of a spin twist. -/
theorem M2 (L : ℕ) [NeZero L] (hs : 0 ≤ s) (hh : 0 < h) :
    Tendsto (fun g : Grid L s => g.answer hh.le) (fine L s)
      (𝓝 (Ry L 1 s (h*vol L))) := by
  have hv : vol L = (L:ℝ)^3 := by simp [vol]
  have ht : h*vol L/(L:ℝ)^3 = h := by rw [← hv,mul_div_cancel_right₀ _ (vol_pos L).ne']
  have ho : offset (Site L) h * pinZ L s h ∅ = fieldZ L s h := by
    rw [HalfPlane.pinZ_field hs,offset,← mul_assoc,← exp_add]
    simp [show h*((L:ℝ)^3/2)+ -(h*(L:ℝ)^3)/2 = 0 by ring]
  simp only [answer,lot,play_gain]
  have he := ((bank_limit L s hh).div (total_limit L s h) (pin_pos hs h).ne').div_const (vol L)
  rw [(show ∀ x a b : ℝ, x/a/b=x/(a*b) from by intros;ring) _ (offset (Site L) h) _,ho] at he
  rw [← transverse L hs,ht,field_extract _ hs,← hv]
  exact he
end Grid

end Dyson.Screen
