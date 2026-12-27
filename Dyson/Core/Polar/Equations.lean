module
public import Dyson.Core.Polar.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


theorem tilt_joint (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (joint L s) = scale L s c * (fieldZ L s (c/(L:ℝ)^3) / fieldZ L s 0) := by
  rw [fieldZ_ratio hs,← joint_mgf L]
  simp only [tilt,total,group,levels,tilter,mul_assoc,Finset.mul_sum]

theorem total_joint (L : ℕ) [NeZero L] (s : ℝ) : total L (joint L s) = 1 := by
  simp only [total,group,levels,joint_marginal,sphere_weight_total]

theorem seam_levels (α : Type) [Fintype α] [DecidableEq α] (h : ℝ) :
    (∑ q ∈ values (mag (α := α)), (Real.exp (h*q):ℂ) • level α q) = field α h := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst τ
    simp [Matrix.sum_apply, level, cut, field, mul_ite, mem_values, Complex.ofReal_exp]
  · simp [Matrix.sum_apply, level, cut, field, hστ]

theorem tilt_z (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (kZ L s) = scale L s c * stress s (field (Site L) (c/(L:ℝ)^3 : ℝ)) := by
  rw [← seam_levels,stress_sum hs,tilt,total]
  simp only [group,levels,tilter,kZ,mul_assoc,← Finset.mul_sum,stress_smul hs]
  congr 1
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,← stress_sum hs,sector_spheres]

theorem tilt_y (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (kY L s) =
      scale L s c * stress s (global (Site L) (xField (c/(L:ℝ)^3 : ℝ))) := by
  have he (h : ℝ) : global (Site L) (xField h) = rev (field (Site L) h) := by
    rw [rev,← global_field,global_mul,global_mul,xField_basis]
  rw [he,← seam_levels,tilt,total]
  simp only [group,levels,tilter,kY,mul_assoc,← Finset.mul_sum]
  congr 1
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,← stress_sum hs]
  simp only [rev,← Finset.sum_mul,← Finset.mul_sum,sector_spheres]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,stress_sum hs,
    stress_smul hs]

theorem normalized (hs : 0 ≤ s) {P : Op (Site L)} (hp : seamZ 1 s P 0 = (fieldZ L s h:ℂ)) :
    stress s P = (fieldZ L s h / fieldZ L s 0) * response L 1 (seamZ 1 s P) := by
  have hh := fieldZ_positive (L:=L) hs h
  have hz := fieldZ_positive (L:=L) hs 0
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [stress,response,curvature,hp,Complex.div_ofReal_re,one_mul]
  field_simp

theorem tilt_Rz (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (kZ L s) = tilt L s c (joint L s) * Rz L 1 s c := by
  have he := fieldZ_z (L:=L) 1 s (by simpa) (c/(L:ℝ)^3)
  rw [one_mul,zGenerating] at he
  rw [tilt_z L hs,normalized hs he,tilt_joint L hs,Rz,zGenerating,mul_assoc]

theorem tilt_Ry (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (kY L s) = tilt L s c (joint L s) * Ry L 1 s c := by
  have he := fieldZ_y (L:=L) 1 s (by simpa) (c/(L:ℝ)^3)
  rw [one_mul,yGenerating_eq] at he
  rw [tilt_y L hs,normalized hs he,tilt_joint L hs,Ry,yGenerating_eq,mul_assoc]

theorem tilt_R (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    tilt L s c (kS L s) = tilt L s c (joint L s) * (Rz L 1 s c + 2*Ry L 1 s c) := by
  rw [mul_add,mul_left_comm _ 2,← tilt_Rz L hs,← tilt_Ry L hs]
  simp only [tilt,total,group,kS,mul_add,mul_left_comm (tilter _ _ _ _) 2,sum_add_distrib,
    Finset.mul_sum]

end Dyson.Core.Polar
