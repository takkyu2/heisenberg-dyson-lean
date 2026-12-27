module
public import Dyson.Core.Revelation.Screen

@[expose] public section
noncomputable section
namespace Dyson.Core.Revelation
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω Ψ ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq ι]
variable {a b : Lift α} {B D : Finset α} {i j : α} {z p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

open Diamagnetic
variable {t : Trial α Ω} (a : Experiment t)

abbrev Data (α Ω : Type) := Ω → Finset α → Finset α → ℝ
def norm (t : Trial α Ω) (z : ℝ) := Ports.count t z ∅ (fun _ _ => 1)
def law (a : Experiment t) (z : ℝ) : Data α Ω →ₗ[ℝ] ℝ where
  toFun f := (∑ r, t.wt r * duet (a.path r) z 0 (f r)) / norm t z
  map_add' f g := by simp [duet,mul_add,sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [duet,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,
      RingHom.id_apply,mul_div_assoc]

theorem law_eq (z : ℝ) (f : Data α Ω) :
    law a z f = (∑ r, t.wt r * duet (a.path r) z 0 (f r)) / norm t z := rfl

theorem law_forget (z : ℝ) (f : Ω → Finset α → ℝ) :
    law a z (fun r B _ => f r B) = assess t z ∅ f := by
  rw [law_eq,assess,count_part,sum_comm]
  simp only [a.record,forget,← Finset.mul_sum,norm]

theorem law_const (hz : z ∈ Set.Icc (0:ℝ) 1) (c : ℝ) :
    law a z (fun _ _ _ => c) = c := by rw [law_forget,assess_const _ _ hz]

theorem norm_pos (t : Trial α Ω) (hz : z ∈ Set.Icc (0:ℝ) 1) : 0 < norm t z :=
  zero_lt_one.trans_le (count_one t ∅ hz)

theorem law_mono (hz : z ∈ Set.Icc (0:ℝ) 1) {f g : Data α Ω}
    (h : ∀ r B, Closed (a.path r) B → ∀ D ∈ inside (a.path r) B, f r B D ≤ g r B D) :
    law a z f ≤ law a z g := by
  rw [law_eq,law_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (duet_mono _ hz fun B hm => h _ B (mem_filter.mp hm).2)
      (t.pos _)) (norm_pos t hz).le

def chargeD (a : Experiment t) : Data α Ω := fun r _ D => -2*shift (a.path r) D
def chargeF (a : Experiment t) : Data α Ω := fun r B D => -2*shift (a.path r) (B \ D)

theorem law_fair (z : ℝ) (f : ℝ → ℝ) : law a z (fun r B D => f (chargeF a r B D)) =
    law a z (fun r B D => f (chargeD a r B D)) := by
  rw [law_eq,law_eq]
  congr 1
  exact sum_congr rfl fun r _ => congrArg _ (fair _ _ (fun _ D => f (-2*shift (a.path r) D)))

def Balanced (a : Experiment t) := ∀ r, ∑ i, (a.path r).disp i = 0

theorem moment_identity (ha : Balanced a) (hh : 0 ≤ h) (f : ℝ → ℝ) :
    Diamagnetic.moment a h f = offset α h * norm t (Real.exp (-h)) *
      law a (Real.exp (-h)) (fun r B D => f (chargeD a r B D)) := by
  have hn : norm t (Real.exp (-h)) ≠ 0 := by
    exact (norm_pos t ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩).ne'
  rw [law_eq,mul_assoc,mul_div_cancel₀ _ hn]
  simp only [Diamagnetic.moment,colored_duet _ h 0 (ha _),Finset.mul_sum,chargeD]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def screenSum (a : Experiment t) : Data α Ω := fun r B _ => full (a.path r) B

theorem full_fourth (hz : z ∈ Set.Icc (0:ℝ) 1) :
    law a z (screenSum a ^ 2) ≤ law a z (chargeD a ^ 4) := by
  rw [law_eq,law_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun B hB => ?_) (t.pos _)) (norm_pos t hz).le
  have h₁ := (mem_filter.mp hB).2
  have he := shift_four _ h₁
  have hn := vacancy_pos _ hz h₁
  have := hz.1
  simp only [bet,zero_mul,Real.exp_zero,mul_one,Pi.pow_apply,screenSum,chargeD,
    mul_pow,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  norm_num
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem law_fourth (ha : Balanced a) (hh : 0 ≤ h) {Y : ℝ}
    (hY : Diamagnetic.moment a h (fun x => x^4) ≤ Y*Diamagnetic.moment a h (fun _ => 1)) :
    law a (Real.exp (-h)) (chargeD a ^ 4) ≤ Y := by
  have hz : Real.exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  rw [moment_identity a ha hh,moment_identity a ha hh,law_const a hz,mul_one,mul_comm Y] at hY
  exact le_of_mul_le_mul_left hY (mul_pos (Real.exp_pos _) (norm_pos t hz))

end Dyson.Core.Revelation
