module
public import Dyson.Core.Labels.Mobile

@[expose] public section
noncomputable section
namespace Dyson.Core.Labels
open Finset Matrix Function Filter Topology Layer FieldLaw HalfPlane Revelation OrbitLaw
open Real (exp exp_pos exp_le_one_iff)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι I : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L n k r q : ℕ} [NeZero L] {s h t z ε : ℝ}
variable {π : Equiv.Perm α} {a : Lift α} {B : Finset α} {l : Filter I}

open Dyson.Core.Geometry
variable [NeZero q]
abbrev Trial (L q : ℕ) := Room L q → Site L → Finset (Site L) → ℝ

def R (s h : ℝ) : Trial L q →ₗ[ℝ] ℝ where
  toFun F := clock s h (fun u => ∑ x, draw h u.1 (F u x)) / Fintype.card (Site L)
  map_add' F G := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib,clock_add,add_div]
  map_smul' a F := by
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,← Finset.mul_sum,OrbitLaw.scale,
      RingHom.id_apply,mul_div_assoc]

theorem R_eq (s h : ℝ) (F : Trial L q) : R s h F =
    clock s h (fun u => ∑ x, draw h u.1 (F u x)) / Fintype.card (Site L) := rfl

theorem R_const (hs : 0 ≤ s) (h c : ℝ) : R (L:=L) (q:=q) s h (fun _ _ _ => c) = c := by
  rw [R_eq]
  simp only [draw_const,sum_const,card_univ,nsmul_eq_mul,clock_const hs]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem R_mono (hs : 0 ≤ s) (hh : 0 ≤ h) {F G : Trial L q}
    (hf : ∀ u x B, Closed (plain u.1) B → F u x B ≤ G u x B) : R s h F ≤ R s h G :=
  div_le_div_of_nonneg_right (clock_mono hs h fun u => sum_le_sum fun x _ =>
    draw_mono hh _ (hf u x)) (Nat.cast_nonneg _)

theorem R_plus (s h : ℝ) (F G : Trial L q) :
    R s h (fun u x B => F u x B + G u x B) = R s h F + R s h G := map_add _ _ _

theorem R_sub (s h : ℝ) (F G : Trial L q) :
    R s h (fun u x B => F u x B - G u x B) = R s h F - R s h G := map_sub _ _ _

theorem R_shift (s h : ℝ) (F : Trial L q) (v : Point) :
    R s h (fun u x => F u (x+proj L v)) = R s h F := by
  rw [R_eq,R_eq]
  congr 2
  funext u
  exact Equiv.sum_comp (Equiv.addRight (proj L v)) (fun x => draw h u.1 (F u x))

theorem R_sum (s h : ℝ) (F : ι → Trial L q) :
    R s h (fun u x B => ∑ i, F i u x B) = ∑ i, R s h (F i) := by
  rw [← map_sum]
  congr 1;funext u x B;simp [Finset.sum_apply]

theorem R_mobile (hs : 0 ≤ s) (h : ℝ) :
    R (L:=L) (q:=q) s h (fun _ x => mobile x) = 2*mL L s h := by
  rw [R_eq,observed_total hs,mul_div_cancel_left₀ _ (by positivity)]

theorem R_plain (s h : ℝ) (F : Room L q → Site L → ℝ) :
    R s h (fun u x _ => F u x) = clock s h (fun u => ∑ x, F u x) / Fintype.card (Site L) := by
  rw [R_eq];simp only [draw_const]

theorem R_flag (s h : ℝ) (r : ℕ) :
    R (L:=L) (q:=q) s h (fun u x _ => flag r u.1 x) = bulk r s h L := by
  rw [R_plain,total_mass,mul_div_cancel_left₀ _ (by positivity)]

end Dyson.Core.Labels
