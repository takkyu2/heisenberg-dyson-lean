module
public import Dyson.Entry.Route

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

def minor (z : ℝ) (D U : M (Site L)) := (1+D-z • U).det

theorem sub_unit (h : Submarkov U) : Within 1 U := by
  intro i j;rw [abs_of_nonneg (h.nonneg i j)];exact h.le_one _ _

theorem Within.grow (h : Within C U) (hh : C ≤ K) : Within K U := fun i j => (h i j).trans hh

theorem unit_sub : Within 1 (1 : M (Site L)) := sub_unit Submarkov.one
theorem patch_sub (B : Finset (Site L)) (x y : Site L) : Submarkov (patch B x y) := by
  constructor
  · intro i j;rw [patch,Matrix.of_apply];split <;> norm_num
  intro i
  by_cases h : i=x ∧ x ∉ B
  · simp [patch,h.1,h.2]
  simp [patch,← and_assoc,h]

theorem Within.times (h : Within 1 U) (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Within 1 ((-z) • U) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.2.le).trans (h i j)

theorem Within.plus {V : M (Site L)} (h : Within C U) (hv : Within K V) :
    Within (C+K) (U+V) := fun i j => (abs_add_le ..).trans (add_le_add (h i j) (hv i j))

variable {W : M (Site L)} {u : ℝ}

theorem last_minor (hz : z ∈ Set.Ico (0:ℝ) 1) (hu : |u| ≤ C)
    (hw : Within 1 W) (ha : Submarkov A) :
    Regular (C+4) (fun X : Aug (Site L) => u*minor z W (A*kernel X)) := by
  have h₀ := (abs_nonneg u).trans hu
  refine ⟨u,1+W,(-z) • A,1,by linarith,(unit_sub.plus hw).grow (by linarith),
    ((sub_unit ha).times hz).grow (by linarith),unit_sub.grow (by linarith),fun X => ?_⟩
  simp only [minor,neg_mul,Matrix.smul_mul,mul_one,neg_smul,sub_eq_add_neg]

theorem first_minor (hz : z ∈ Set.Ico (0:ℝ) 1) (hu : |u| ≤ C)
    (hw : Within 1 W) (ha : Submarkov A) (hU : Submarkov U) :
    Regular (C+4) (fun X : Aug (Site L) => u*minor z W ((A+kernel X)*U)) := by
  have h₀ := (abs_nonneg u).trans hu
  refine ⟨u,1+W+(-z) • (A*U),(-z) • 1,U,by linarith,
    ((unit_sub.plus hw).plus ((sub_unit (ha.mul hU)).times hz)).grow (by linarith),
    (unit_sub.times hz).grow (by linarith),(sub_unit hU).grow (by linarith),fun X => ?_⟩
  simp only [minor,neg_mul,Matrix.smul_mul,one_mul,Matrix.add_mul,smul_add,neg_smul,sub_eq_add_neg,
    neg_add,add_assoc]

end Dyson.Entry
