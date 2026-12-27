module
public import Dyson.Core.Window.Bound

@[expose] public section
noncomputable section
namespace Dyson.Core.Thinning
open Finset Matrix Dyson.Core.Symmetric Window HalfPlane Network Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : M α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
variable {D Z : E → Finset ι} {X : E → M α} {Y : ι → M α} {S B₀ : Finset ι}

open scoped Matrix.Norms.Operator
def Good (A : M α) := ∀ i j, 0 ≤ A i j
def Below (A B : M α) := ∀ i j, A i j ≤ B i j

theorem Good.one : Good (1:M α) := fun i j => by rw [Matrix.one_apply]; split <;> norm_num
theorem Good.zero : Good (0:M α) := fun _ _ => le_rfl
theorem Good.add (ha : Good A) (hb : Good B) : Good (A+B) :=
  fun i j => add_nonneg (ha i j) (hb i j)
theorem Good.mul (ha : Good A) (hb : Good B) : Good (A*B) :=
  fun i j => sum_nonneg (fun k _ => mul_nonneg (ha i k) (hb k j))
theorem Good.scale (ha : Good A) (hs : 0 ≤ s) : Good (s • A) :=
  fun i j => mul_nonneg hs (ha i j)
theorem Good.sum {u : Finset E} (hx : ∀ e ∈ u, Good (X e)) : Good (∑ e ∈ u, X e) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_nonneg fun e he => hx e he i j
theorem Good.prod {u : Finset ι} (hx : ∀ e ∈ u, Good (Y e)) : Good (block u Y) :=
  block_prop Good.one (fun _ _ => Good.mul) hx

theorem Below.diff (h : Below A B) : Good (B-A) :=
  fun i j => sub_nonneg.mpr (h i j)
theorem Below.trans (ha : Below A B) (hb : Below B H) : Below A H :=
  fun i j => (ha i j).trans (hb i j)
theorem Below.right (h : Below A B) (hw : Good W) : Below (A*W) (B*W) :=
  fun i j => sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h i k) (hw k j)
theorem Below.left (h : Below A B) (hw : Good W) : Below (W*A) (W*B) :=
  fun i j => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k j) (hw i k)
theorem Good.pow (ha : Good A) (n : ℕ) : Good (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Good.one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

def coeff (s : ℝ) (n : ℕ) := (n.factorial:ℝ)⁻¹ * s^n

theorem coeff_pos (hs : 0 < s) (n : ℕ) : 0 < coeff s n := by unfold coeff; positivity
theorem coeff_sum (s : ℝ) (A : M α) (i j : α) :
    HasSum (fun n => coeff s n * (A^n) i j) (exp (s • A) i j) := by
  let φ := Matrix.entryLinearMap ℝ ℝ i j
  have he := (exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).map φ φ.continuous_of_finiteDimensional
  simpa only [smul_pow,smul_smul,map_smul,smul_eq_mul,Function.comp_def,coeff] using! he

theorem Good.heat (ha : Good A) (hs : 0 ≤ s) : Good (exp (s • A)) := by
  intro i j
  rw [← (coeff_sum s A i j).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by unfold coeff; positivity) (ha.pow n i j)

theorem Below.heat (h : Below A B) (ha : Good A) (hs : 0 ≤ s) :
    Below (exp (s • A)) (exp (s • B)) := by
  have hb : Good B := fun i j => (ha i j).trans (h i j)
  have he (n : ℕ) : Below (A^n) (B^n) := by
    induction n with
    | zero => simp only [pow_zero]; exact fun _ _ => le_rfl
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (ih.right ha).trans (h.left (hb.pow n))
  exact fun i j => hasSum_le (fun n => mul_le_mul_of_nonneg_left (he n i j)
    (by unfold coeff; positivity)) (coeff_sum s A i j) (coeff_sum s B i j)

end Dyson.Core.Thinning
