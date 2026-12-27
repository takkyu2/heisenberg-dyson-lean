module
public import Dyson.Core.Arc.Series

@[expose] public section
noncomputable section
namespace Dyson.Core.Arc
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Angular Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B P : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Dyson.Core.Vector Dilute
open scoped Matrix.Norms.Operator
namespace Experiment
variable {t : Trial α Ω} (a : Experiment t)

theorem gain_matrix (hh : 0 < h) :
    assess t (Real.exp (-h)) ∅ (a.value (Real.exp (-h))) =
      extract 2 (rev (field α h)) a.mat / extract 0 (field α h) a.mat := by
  have hz : Real.exp (-h) ∈ Set.Ico (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hf (b : Lift α) : extract 0 (field α h) (liftM b) =
      offset α h * (trace (W b.perm (Real.exp (-h)))).re := by
    rw [mass_extract,field_tilt,transported,Matrix.smul_mul,trace_smul,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl
  rw [a.assess_eq hz]
  simp only [mat,map_sum,map_smul,smul_eq_mul,obs_extract,obs_X,hf,
    mul_left_comm (t.wt _) (offset α h),← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (show offset α h ≠ 0 from (Real.exp_pos _).ne')).symm

end Experiment

def sampleGain (hL : 3 ≤ L) (p z : ℝ) (n : ℕ) := if hp : p ∈ Set.Icc (0:ℝ) 1 then
  assess (many L hp n).trial z ∅ ((schedule hL hp n).value z) / (L:ℝ)^3 else 0

theorem gain_limit (hL : 3 ≤ L) {u : ℕ} (hs : Bracket s u) (hc : 0 < c) :
    Tendsto (fun j => sampleGain hL (dt s u j) (Real.exp (-(c/(L:ℝ)^3))) (slices u j)) atTop
      (𝓝 (Ry L 1 s c)) := by
  let h := c/(L:ℝ)^3
  have hh : 0 < h := by unfold h; positivity
  have ht := mat_limit (L:=L) hs
  have ha := ((extract 2 (rev (field (Site L) h))).continuous_of_finiteDimensional.tendsto _).comp ht
  have hb := ((extract 0 (field (Site L) h)).continuous_of_finiteDimensional.tendsto _).comp ht
  have hn : extract 0 (field (Site L) h) (evolution L s) ≠ 0 := by
    rw [field_extract L hs.pos.le]; exact (fieldZ_positive hs.pos.le _).ne'
  rw [← transverse L hs.pos.le c]
  refine ((ha.div hb hn).div_const ((L:ℝ)^3)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),(dt_zero s u).eventually (gt_mem_nhds zero_lt_one)]
    with j hj hp
  have hm : dt s u j ∈ Set.Icc (0:ℝ) 1 := ⟨(hs.time hj).pos.le,le_of_lt hp⟩
  rw [sampleGain,dite_eq_left hm,Experiment.gain_matrix _ hh,mat_schedule]
  rfl

end Dyson.Core.Arc
