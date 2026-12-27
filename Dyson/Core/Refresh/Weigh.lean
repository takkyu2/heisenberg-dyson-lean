module
public import Dyson.Core.Refresh.Combine

@[expose] public section
noncomputable section
namespace Dyson.Core.Refresh
open Finset Matrix Function Filter Topology Arc Layer Arch Switches Ledger Sweeps Dilute Bridge
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k m q : ℕ} [NeZero L] {s h t z p ε : ℝ}
variable {B : Finset (Site L)} {x y : Sheet (Edge L) n} {l : List (Edge L)}
variable {hp : p ∈ Set.Icc (0:ℝ) 1}

open Labels

abbrev Sample (L n : ℕ) := Page L n → Finset (Site L) → ℝ

def weigh (p h : ℝ) : Sample L n →ₗ[ℝ] ℝ where
  toFun F := E (value h) p fun x => draw h (endMap day x) (F x)
  map_add' F G := by simp only [Pi.add_apply,map_add,E_add]
  map_smul' a F := by simp only [Pi.smul_apply,map_smul,smul_eq_mul,E_scale,RingHom.id_apply]

theorem weigh_eq (p h : ℝ) (F : Sample L n) : weigh p h F =
    E (value h) p fun x => draw h (endMap day x) (F x) := rfl

theorem weigh_const (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h) (c : ℝ) :
    weigh (L:=L) (n:=n) p h (fun _ _ => c) = c := by
  simp only [weigh_eq,draw_const]
  exact (valid L n hh hp).const c

theorem weigh_mono (hp : p ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h) {F G : Sample L n}
    (hf : ∀ x B, Revelation.Closed (play (logbook x)) B → F x B ≤ G x B) :
    weigh p h F ≤ weigh p h G := by
  apply (valid L n hh hp).mono
  intro x
  apply draw_mono hh
  intro B hB
  apply hf
  rw [Revelation.Closed,play_logbook];exact hB

theorem outcome (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (F : Strip L → Finset (Site L) → ℝ) (h : ℝ) :
    Ports.count (many L hp n).trial (exp (-h)) ∅ (fun i => F (tape L hp n i)) =
    ∑ x : Page L n, wgt (value h) p x * draw h (endMap day x) (F (logbook x)) := by
  let W (l : Strip L) := ∑ B, Pin.part (exp (-h)) (Exposure.move (play l).perm) B * F l B
  rw [Pin.count_part,sum_comm]
  simp only [← Finset.mul_sum,(schedule hL hp n).record,(record_tape hL hp n).path]
  rw [tape_avg hp n W]
  refine sum_congr rfl fun x _ => ?_
  rw [wgt,value,draw_eq,mul_assoc]
  simp only [W,play_logbook]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun B _ => by
    rw [Labels.weight,← mul_assoc,mul_div_cancel₀ _ (phase_pos _ _).ne']

theorem assess_eq (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (F : Strip L → Finset (Site L) → ℝ) (h : ℝ) :
    Ports.assess (many L hp n).trial (exp (-h)) ∅ (fun i => F (tape L hp n i)) =
    weigh (n:=n) p h (fun x => F (logbook x)) := by
  rw [Ports.assess,outcome hL,outcome hL hp n (fun _ _ => 1),weigh_eq,E]
  simp only [draw_const,mul_one]

theorem sample_eq (hL : 3 ≤ L) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (h : ℝ) :
    sampleGain hL p (exp (-h)) n = weigh (L:=L) (n:=n) p h
      (fun x B => gain (exp (-h)) (panel p x B)) / (L:ℝ)^3 := by
  let F (l : Strip L) (B : Finset (Site L)) := gain (exp (-h)) (Matrix.of fun i j =>
    avg (fun _ => p) fun y : Page L n => raw (play (renew B l (logbook y))) B i j)
  change _ = weigh (n:=n) p h (fun x => F (logbook x)) / _
  rw [sampleGain,dite_eq_left hp,← assess_eq hL hp n F h]
  congr 2
  funext i B
  change gain _ ((schedule hL hp n).layerAt i B) = _
  rw [renewed]

end Dyson.Core.Refresh
