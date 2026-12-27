module
public import Dyson.Flat.Project

@[expose] public section
noncomputable section
namespace Dyson.Flat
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

theorem cost_step (μ : Mesh L) (x : Site L) :
    μ.atom (fun c => rad (inc c x)) = 6*μ.d := by
  rw [Mesh.jump μ x rad]
  have hm : ∑ v ∈ dirs, rad v = 6 := (sum_congr rfl (g:=fun _ => (1:ℝ))
    (fun _ hv => rad_one hv)).trans (by simp [Cubic.dirs_card])
  simp only [rad_zero,sub_zero,hm];ring

theorem cost (μ : Mesh L) (n : ℕ) (x : Site L) :
    μ.run n (fun r => rad (disp r x)) ≤ 6*n*μ.d := by
  induction n with
  | zero => simp [disp]
  | succ n ih =>
    rw [Mesh.back]
    simp only [disp_join,disp,add_zero]
    apply le_trans ((μ.run n).mono (fun r => μ.atom.mono (fun c =>
      rad_add (disp r x) (inc c (dest r x)))))
    simp only [Avg.add,cost_step,Avg.const,Nat.cast_succ];linarith

theorem indicator (μ : Mesh L) (x y : Site L) :
    ∃ p : Cubic.Site, ∀ r : Story L,
      Ledger.one (dest r x = y) ≤ Cubic.delta (p+disp r x) + 2*rad (disp r x)/L := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (NeZero.pos L)
  suffices ∃ p : Cubic.Site, ∀ r : Story L, dest r x = y → rad (disp r x) < L/2 →
      p + disp r x = 0 by
    obtain ⟨p,hp⟩ := this
    refine ⟨p,fun r => ?_⟩
    have h₀ := rad_nn (disp r x)
    by_cases hx : dest r x = y
    · by_cases ht : rad (disp r x) < L/2
      · simp [Ledger.one,hx,hp r hx ht,Cubic.delta];positivity
      have hu : 1 ≤ 2*rad (disp r x)/L := by rw [le_div_iff₀ hl];linarith
      simp only [Ledger.one,hx,ite_true,Cubic.delta];split <;> linarith
    simp only [one_zero,ite_eq_right hx,Cubic.delta];split <;> positivity
  by_cases ha : ∃ w : Story L, dest w x = y ∧ rad (disp w x) < L/2
  · obtain ⟨w,hw,hlw⟩ := ha
    refine ⟨-disp w x,fun r hr hlr => ?_⟩
    have he : disp w x = disp r x := by
      apply smaller (L:=L) (by linarith)
      apply add_left_cancel (a:=x)
      rw [landing μ.wide,landing μ.wide,hr,hw]
    rw [he,neg_add_cancel]
  exact ⟨0,fun r hr hlr => (ha ⟨r,hr,hlr⟩).elim⟩

theorem P_upper (μ : Mesh L) (n : ℕ) (x y : Site L) :
    P μ n x y ≤ heat (n*μ.d) 0 + 144*n*μ.d^2 + 12*(n*μ.d)/L := by
  obtain ⟨p,hp⟩ := indicator μ x y
  apply le_trans ((μ.run n).mono hp)
  rw [Avg.add,Avg.div,Avg.scale]
  apply add_le_add
  · change liftP μ n x p ≤ _
    linarith [(abs_le.mp (lift_bound μ n x p)).2,
      (le_abs_self _).trans (Influx.heat_max le_rfl p (t:=n*μ.d))]
  exact div_le_div_of_nonneg_right (by linarith [cost μ n x]) (by positivity)

end Dyson.Flat
