module
public import Dyson.Contact.Tape

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

open Revelation (duet duet_mono fair)
open Shelter (integral)

theorem exp_pair (x y : ℝ) : exp (x+y) ≤ (exp (2*x)+exp (2*y))/2 := by
  rw [two_mul,two_mul,Real.exp_add,Real.exp_add,Real.exp_add]
  nlinarith only [sq_nonneg (exp x-exp y)]

theorem screened (hh : 0 ≤ h) (V : Edge L → ℝ) (r : Story L) :
    density h r * Labels.draw h (dest r) (fun B => exp (integral V B (tape r))) ≤
      duet (roll r) (exp (-h)) 0 (fun _ D => exp (2*integral V D (tape r))) := by
  rw [Screen.density,← roll_perm,Labels.product]
  let F (_ D : Finset (Site L)) := exp (2*integral V D (tape r))
  apply le_trans (b:=duet (roll r) (exp (-h)) 0 (fun B D => (F B D + F B (B \ D))/2))
  · apply duet_mono _ (Labels.range hh)
    intro B _ D hd;rw [BoxFlux.integral_split (mem_filter.mp hd).2]
    exact exp_pair ..
  change _ ≤ duet _ _ _ F
  have ha := fair (roll r) (exp (-h)) F
  unfold duet at *
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  rw [ha];exact le_of_eq (by ring)

def current (V : Edge L → ℝ) (a : Play L) := integral V a.2 (tape a.1)

theorem moment_le (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (V : Edge L → ℝ) :
    team μ n hh (fun a => exp (current V a)) ≤
    μ.run n (fun r => meter h (hop V r)) / (Arc.offset (Site L) h * total μ n h) := by
  rw [play_eq,← div_div]
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  rw [le_div_iff₀ (Tracks.offset_pos ..),mul_comm,← Avg.scale]
  apply Avg.mono;intro r
  change _ ≤ (trace (field (Site L) h * (BoxFlux.twist V (roll r) (tape r))ᵀ)).re
  rw [BoxFlux.trace_twist]
  exact mul_le_mul_of_nonneg_left (screened hh V r) (Tracks.offset_pos ..).le

theorem ratio_limit (s h : ℝ) (hs : 0 ≤ s) (V : Edge L → ℝ) :
    Tendsto (fun g : Grid L s => g.p.run (g.n+g.n) (fun r => meter h (hop V r)) /
      (Arc.offset (Site L) h * total g.p (g.n+g.n) h)) (fine L s)
      (𝓝 (targetZ s h V/fieldZ L s h)) := by
  have he := (Grid.total_limit L s h).const_mul (Arc.offset (Site L) h)
  have ht : Arc.offset (Site L) h * exp (-h*(L:ℝ)^3/2) = 1 := by
    rw [Arc.offset,← Real.exp_add,show ↑(Fintype.card (Site L)) = (L:ℝ)^3 by simp,
      show h*((L:ℝ)^3/2)+ -h*(L:ℝ)^3/2 = 0 by ring,Real.exp_zero]
  rw [HalfPlane.pinZ_field hs,← mul_assoc,ht,one_mul] at he
  exact (meter_limit s h V).div he (fieldZ_positive hs h).ne'

end Dyson.Contact
