module
public import Dyson.Core.Conduct.Path

@[expose] public section
noncomputable section
namespace Dyson.Core.Conduct
open Finset Matrix Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Enclosure (Link Graph network edge Spans origin neighbor)
open Extension (Band arrow stop cut diff fourth)
open Tie (smooth)
open Shelves (Well Width Booked)
open Dilute (Bracket)
open Probe (ahead prob)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {m k j N : ℕ} {s τ C ε : ℝ}
variable {M : Model} {a : Root M} {u v w : Point} {G : Graph}
variable {F D : Root M → ℝ}

def total (N : ℕ) (a : Root M) := ∑ u ∈ cube 0 N, loss (a.shift u)

theorem total_nn (N : ℕ) (a : Root M) : 0 ≤ total N a :=
  sum_nonneg fun _ _ => loss_nn _

theorem total_mean (N : ℕ) (M : Model) :
    M.pool (total N) = (cube 0 N).card * M.pool loss := by
  unfold total
  rw [Avg.sum]
  simp only [pool_shift,sum_const,nsmul_eq_mul]

theorem bound (hτ : 0 < τ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M} (a : Root M) (u v : Point), near 0 u N → near 0 v N →
      Link (network N τ a) u v → |height a v-height a u| ≤ C*total N a := by
  obtain ⟨c,hc,hp⟩ := uniform_length N
  refine ⟨c/τ,div_nonneg hc hτ.le,?_⟩
  intro M a u v hu hv hl
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine hp (height a) _ (div_nonneg (total_nn ..) hτ.le) (filter_subset ..) hu hv hl ?_
  intro i hi
  obtain ⟨he,ht⟩ := mem_filter.mp hi
  rw [le_div_iff₀ hτ,mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
    ((adjacent a i.1 i.2).trans (single_le_sum (f:=fun v => loss (a.shift v))
      (fun _ _ => loss_nn _) (mem_product.mp he).1))

end Dyson.Core.Conduct
