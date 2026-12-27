module
public import Dyson.Core.Refresh.Returns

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

theorem quadrature (p z : ℝ) (a b c : PathFn L n) :
    energy p (a + z • b - c) =
      energy p a + 2*z*tally p (a*b) + z^2*energy p b - energy p c -
      2*tally p ((a + z • b - c)*c) := by
  have h : (fun i y => ((a + z • b - c) i y)^2) =
      (fun i y => a i y ^ 2) + (2*z) • (a*b) + z^2 • (fun i y => b i y ^ 2)
      - (fun i y => c i y ^ 2) - (2:ℝ) • ((a + z • b - c)*c) := by
    funext i y
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  simp only [energy,h,map_sub,map_add,map_smul,smul_eq_mul]

theorem K2 (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) :
    gain z (panel p x B) = energy p (corrected p z x B) + (1-z^2)*dist2 (F p z x B) := by
  rw [corrected,quadrature,front_energy,normal_energy,gain_expression]
  have he := orthogonal hp hz hc (F p z x B)
  unfold corrected at he
  rw [he];ring

def grad (x : Page L n) (B : Finset (Site L)) (f : Site L → ℝ) : PathFn L n :=
  front x B f - normal f

theorem energy_pos (hp : p ∈ Set.Icc (0:ℝ) 1) (a : PathFn L n) : 0 ≤ energy p a :=
  tally_nonneg hp fun _ _ => sq_nonneg _

theorem dist2_pos (g : Site L → ℝ) : 0 ≤ dist2 g := sum_nonneg fun _ _ => sq_nonneg _

theorem control (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) :
    (1-z)*dist2 (F p z x B) ≤ gain z (panel p x B) := by
  rw [K2 hp hz hc]
  linarith [mul_nonneg (show 0 ≤ z-z^2 by nlinarith [hz.1,hz.2]) (dist2_pos (F p z x B)),
    energy_pos hp (corrected p z x B)]

theorem K3 (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hc : Revelation.Closed (play (logbook x)) B) :
    energy p (grad x B (F p z x B)) ≤ 3 * (gain z (panel p x B) + energy p (delta x B)) := by
  have h (u v w : ℝ) : (v-w)^2 ≤ 3*((u+z*v-w)^2 + u^2 + (1-z^2)*v^2) := by
    have ha : 0 ≤ (z-z^2)*v^2 := mul_nonneg (by nlinarith [hz.1,hz.2]) (sq_nonneg _)
    linarith [sq_nonneg ((u+z*v-w)+u),sq_nonneg ((u+z*v-w)-(1-z)*v),
      sq_nonneg (-u-(1-z)*v)]
  rw [K2 hp hz hc,← front_energy p x B]
  let a := corrected p z x B
  let b := delta x B
  let c := front x B (F p z x B)
  calc
    _ ≤ tally p (fun i y => 3*((a i y)^2 + (b i y)^2 + (1-z^2)*(c i y)^2)) :=
      tally_mono hp fun i y => h (b i y) (c i y) (F p z x B i)
    _ = _ := by
      rw [tally_scale,tally_add,tally_add,tally_scale]
      change 3*(energy p a + energy p b + (1-z^2)*energy p c) = _
      simp only [a,b,c]; ring

end Dyson.Core.Refresh
