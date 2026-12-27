module
public import Dyson.Core.Windows.Energy
public import Dyson.Core.FreeEnergy.Reduction

@[expose] public section
noncomputable section
namespace Dyson.Core.Windows
open Finset Matrix MeasureSpin Boxes Packing FreeEnergy Angular Quantum Dyson.Core.Geometry Filter Topology
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Site L → ι}
variable {g f : Site L → ℝ} {σ : Spin (Site L)}

open NormedSpace
variable {G : Op (Site L)} {T : Two} {p : ℝ}

theorem measurement (hs : 0 ≤ s) (U : BasisChange Bool) (g : Spin (Site L) → ℝ) :
    avg (exp (torusOp L s 0)) (change (big (Site L) U) (rd g)) =
      ∑ σ, spinLaw s 0 σ * g σ := by
  rw [avg_apply,trace_mul_comm]
  simp only [change,big,global_star]
  exact axis_average hs (Unitary.toUnits U) g

theorem selected_bound (hs : 0 ≤ s) (hη : 0 < η) (ha : Axis T)
    (hg : Selected (torusOp L s 0) G) (hp : 0 < p)
    (he : p = size G / trExp (torusOp L s 0)) (ht : chance L B s η ≤ η*p) :
    avg G (scatter B T L) ≤ 1/(L:ℝ)^3 * avg G ((Quantum.copies (Site L) T)^2) +
      2*η*(L:ℝ)^3 := by
  obtain ⟨U,rfl⟩ := ha
  let V := (L:ℝ)^3
  let I (σ : Spin (Site L)) := if η*V < variance B σ then (1:ℝ) else 0
  let F := big (Site L) U
  have hc : avg (exp (torusOp L s 0)) (change F (rd I)) = chance L B s η := by
    rw [measurement hs,chance,Dyson.Core.prob,tsum_fintype]
    exact sum_congr rfl fun σ _ => by simp [I,V,Set.indicator,mul_ite]
  have hu := hg.bound F I (by intro σ; unfold I; split <;> simp) he
  rw [hc] at hu
  have hd := le_of_mul_le_mul_right (hu.trans ht) hp
  have hv : 0 < V := volume_pos _
  have hn : ∀ σ, variance B σ - V*I σ ≤ η*V := by
    intro σ; unfold I; split
    · rw [mul_one]; exact (sub_nonpos.mpr (var_bound B σ)).trans (by positivity)
    next hx => rw [mul_zero,sub_zero]; exact le_of_not_gt hx
  have hr := hg.state.rd_bound F hn
  have hr' : rd (fun σ => variance B σ - V*I σ) =
      rd (variance B) - (V:ℂ) • rd I := by
    ext σ τ; by_cases h : σ=τ <;> simp [rd,h]
  rw [hr',show ∀ A D, change F (A-D) = change F A - change F D by
    intros; simp [change,mul_sub,sub_mul],change_scalar,map_sub,avg_smul] at hr
  have hh := congrArg (avg G) ((identity B L (change U sz)).symm.trans (deviation_measure B L U))
  rw [map_sub,map_smul,smul_eq_mul] at hh
  change avg G _ - _ = avg G (change F (rd (variance B))) at hh
  unfold V at *
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hd hv.le]

end Dyson.Core.Windows
