module
public import Dyson.Entry.D5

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

theorem visit_sum (hu : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    HasSum (fun j : ℕ => z^(j+1)*(U^(j+1)) x x) (visit z U x) := by
  have hh := (neumann (Below.powers hz ((Below.refl hu.nonneg).scale hz.1) hu)).2 x x
  simpa only [visit,sum_range_one,pow_zero,Matrix.one_apply_eq,smul_pow,Matrix.smul_apply,
    smul_eq_mul,mul_one] using (hasSum_nat_add_iff' 1).mpr hh

theorem visit_lower (hu : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) (J : ℕ) :
    ∑ j ∈ range J, z^(j+1)*(U^(j+1)) x x ≤ visit z U x :=
  by
    rw [← (visit_sum hu hz x).tsum_eq]
    exact (visit_sum hu hz x).summable.sum_le_tsum _ fun _ _ =>
      mul_nonneg (pow_nonneg hz.1 _) ((hu.pow _).nonneg _ _)

theorem start_at (μ : Mesh L) (B : Finset (Site L)) (hx : x ∉ B) (r : Story L)
    (U : M (Site L)) (y : Site L) :
    (start μ B x r * U) x y = U (dest r x) y := by
  have h (j : Site L) : kernel (sheet μ (insert x B) r) x j = 0 := by
    rw [kernel_apply,sheet,Matrix.of_apply]
    simp only [← kernel_apply,raw_row,mem_insert,true_or,↓reduceIte,ite_self,Avg.const]
  simp [Matrix.mul_apply,start,h,patch,hx,ite_mul]

theorem toll_lower (hz : z ∈ Set.Ico (0:ℝ) 1) (μ : Mesh L) (B : Finset (Site L))
    (hx : x ∉ B) (r w : Story L) (J : ℕ) :
    ∑ j ∈ range J, z^(j+1)*
      (finish μ B r w * (roundTrip μ B x r w)^j) (dest r x) x ≤ toll μ B x z r w := by
  apply le_of_eq_of_le _ (visit_lower (round_sub μ B x r w) hz x J)
  exact sum_congr rfl fun j _ => by
    rw [pow_succ' (roundTrip μ B x r w),roundTrip,Matrix.mul_assoc,start_at _ _ hx]

theorem charged_nn (hz : z ∈ Set.Ico (0:ℝ) 1) (g : Grid L s) (x : Site L) (a : Play L) :
    0 ≤ charged g z x a := by
  apply mul_nonneg (by unfold Labels.mobile Ledger.one;split <;> norm_num)
  exact le_trans (by simp) (visit_lower (round_sub ..) hz x 0)

end Dyson.Entry
