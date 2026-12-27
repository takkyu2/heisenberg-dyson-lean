module
public import Dyson.Core.Revelation.Law

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Diamagnetic Dilute Dyson.Core.Vector
open scoped Matrix.Norms.Operator
variable {t : Trial α Ω}

theorem extract_spin (h : ℝ) (a : Lift α) :
    extract 2 (field α h) (liftM a) = colored a h (fun x => x^2) := by
  rw [extract_apply,← complexify_z,colored]
  simp [complexify,Arc.jet]

theorem moment_zero (h : ℝ) (a : Lift α) :
    extract 0 (field α h) (liftM a) = colored a h (fun _ => 1) := by
  rw [extract_apply,← complexify_z,colored]
  simp [complexify,Arc.jet]

theorem charge_matrix (a : Experiment t) (ha : Balanced a) (hh : 0 ≤ h) :
    law a (Real.exp (-h)) (chargeD a ^ 2) = extract 2 (field α h) a.mat / extract 0 (field α h) a.mat := by
  have hz : Real.exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  have hp := mul_pos (show 0 < offset α h from Real.exp_pos _) (norm_pos t hz)
  simp only [Experiment.mat,map_sum,map_smul,smul_eq_mul,extract_spin,moment_zero]
  change _ = Diamagnetic.moment a h (fun x => x^2) / Diamagnetic.moment a h (fun _ => 1)
  rw [moment_identity a ha hh,moment_identity a ha hh,law_const a hz,mul_one,mul_div_cancel_left₀ _ hp.ne']
  rfl

theorem z_axis (L : ℕ) [NeZero L] (hs : 0 ≤ s) (c : ℝ) :
    (extract 2 (field (Site L) (c/(L:ℝ)^3 : ℝ)) (evolution L s) /
      extract 0 (field (Site L) (c/(L:ℝ)^3 : ℝ)) (evolution L s)) / (L:ℝ)^3 = Rz L 1 s c := by
  have he := fieldZ_z (L:=L) 1 s (by simpa) (c/(L:ℝ)^3)
  rw [one_mul,zGenerating] at he
  have h₁ := stress_extract hs (field (Site L) (c/(L:ℝ)^3 : ℝ))
  rw [Polar.normalized hs he] at h₁
  have hz := fieldZ_positive (L:=L) hs 0
  have hh := fieldZ_positive (L:=L) hs (c/(L:ℝ)^3)
  rw [field_extract _ hs,Rz,zGenerating]
  field_simp at h₁ ⊢
  linarith

def sampleD (hL : 3 ≤ L) (p z : ℝ) (n : ℕ) := if hp : p ∈ Set.Icc (0:ℝ) 1 then
  law (schedule hL hp n) z (chargeD (schedule hL hp n)^2) / (L:ℝ)^3 else 0

theorem charge_limit (hL : 3 ≤ L) {u : ℕ} (hs : Bracket s u) (hc : 0 < c) :
    Tendsto (fun j => sampleD hL (dt s u j) (Real.exp (-(c/(L:ℝ)^3))) (slices u j)) atTop
      (𝓝 (Rz L 1 s c)) := by
  let h := c/(L:ℝ)^3
  have hh : 0 < h := by unfold h; positivity
  have ht := mat_limit (L:=L) hs
  have ha := ((extract 2 (field (Site L) h)).continuous_of_finiteDimensional.tendsto _).comp ht
  have hb := ((extract 0 (field (Site L) h)).continuous_of_finiteDimensional.tendsto _).comp ht
  have hn : extract 0 (field (Site L) h) (evolution L s) ≠ 0 := by
    rw [field_extract L hs.pos.le]; exact (fieldZ_positive hs.pos.le _).ne'
  rw [← z_axis L hs.pos.le c]
  refine ((ha.div hb hn).div_const ((L:ℝ)^3)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),(dt_zero s u).eventually (gt_mem_nhds zero_lt_one)]
    with j hj hp
  have hm : dt s u j ∈ Set.Icc (0:ℝ) 1 := ⟨(hs.time hj).pos.le,le_of_lt hp⟩
  rw [sampleD,dite_eq_left hm,charge_matrix _ (schedule_total hL hm _) hh.le,mat_schedule]
  rfl

end Dyson.Core.Revelation
