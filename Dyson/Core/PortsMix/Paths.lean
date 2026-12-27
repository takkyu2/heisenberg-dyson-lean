module
public import Dyson.Core.PortsMix.Delta

@[expose] public section
noncomputable section
namespace Dyson.Core.PortsMix
open Finset Matrix HalfPlane Function Network
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
variable {A B C D P S T U V : Finset α} {w : Ω → ℝ} {X : Ω → Finset α}
variable {i j : α} {k n : ℕ} {p z b : ℝ}
variable {ρ : α → ℝ} {μ : Equiv.Perm α → ℝ} {σ τ δ : Equiv.Perm α} {m : Sample α}

def lap (σ : Equiv.Perm α) (z : ℝ) (i j : α) (n : ℕ) :=
  if (σ^n) i = j then z^n else 0

theorem path_sum (hz : z ∈ Set.Ico (0:ℝ) 1) (σ : Equiv.Perm α) (i j : α) :
    Summable (lap σ z i j) :=
  Summable.of_nonneg_of_le (fun n => by unfold lap; split; exact pow_nonneg hz.1 _; exact le_rfl)
    (fun n => by unfold lap;split;exact le_rfl;exact pow_nonneg hz.1 _)
    (summable_geometric_of_lt_one hz.1 hz.2)

def flow (z : ℝ) (σ : Equiv.Perm α) : M α :=
  Matrix.of fun i j => 1/(Fintype.card α:ℝ) + ∑' n, lap σ z i j n

theorem flow_toll (hz : z ∈ Set.Ico (0:ℝ) 1) (σ : Equiv.Perm α) :
    Toll (fun _ => z) σ (flow z σ) := by
  have hn i j n : 0 ≤ lap σ z i j n := by
    unfold lap;split;exact pow_nonneg hz.1 _; exact le_rfl
  constructor
  · intro i j
    have : Nonempty α := ⟨i⟩
    exact add_pos_of_pos_of_nonneg (by have := Fintype.card_pos (α:=α);positivity)
      (tsum_nonneg (hn i j))
  · intro i
    have he := (path_sum hz σ i (σ i)).le_tsum 1 (fun n _ => hn i _ n)
    rw [lap,pow_one,ite_eq_left rfl,pow_one] at he
    exact he.trans (le_add_of_nonneg_left (by positivity))
  intro i j
  have he : z * ∑' n, lap σ z (σ i) j n = ∑' n, lap σ z i j (n+1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [lap,pow_succ σ,Equiv.Perm.mul_apply,pow_succ' z,mul_ite,mul_zero]
  simp only [flow,Matrix.of_apply,mul_add,he]
  rw [(path_sum hz σ i j).tsum_eq_zero_add]
  exact add_le_add (mul_le_of_le_one_left (by positivity) hz.2.le)
    (le_add_of_nonneg_left (hn i j _))

theorem flow_lines {Y : α → α → ℕ → ℝ} (h : ∀ i j, Summable (Y i j))
    (hz : z ∈ Set.Ico (0:ℝ) 1) (i : α) (he : ∀ n, ∑ j, Y i j n = z^n) :
    (∑ j, (1/(Fintype.card α:ℝ) + ∑' n, Y i j n)) ≤ 2/(1-z) := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Summable.tsum_finsetSum
    (fun j _ => h i j)]
  have h0 : Nonempty α := ⟨i⟩
  have h1 : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=α)).ne'
  simp only [he,tsum_geometric_of_lt_one hz.1 hz.2,mul_one_div_cancel h1,← one_div]
  have := sub_pos.mpr hz.2
  field_simp
  linarith [hz.1]

theorem flow_row (hz : z ∈ Set.Ico (0:ℝ) 1) (σ : Equiv.Perm α) (i : α) :
    ∑ j, flow z σ i j ≤ 2/(1-z) :=
  flow_lines (Y:=lap σ z) (path_sum hz σ) hz i (fun n => by simp [lap])

theorem flow_col (hz : z ∈ Set.Ico (0:ℝ) 1) (σ : Equiv.Perm α) (j : α) :
    ∑ i, flow z σ i j ≤ 2/(1-z) := by
  apply flow_lines (Y:=fun j i => lap σ z i j) (fun i j => path_sum hz σ _ _) hz j
  intro n
  exact (Equiv.sum_comp (σ^n) (fun k => if k = j then z^n else 0)).trans (by simp)

end Dyson.Core.PortsMix
