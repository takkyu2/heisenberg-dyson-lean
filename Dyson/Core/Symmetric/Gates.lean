module
public import Dyson.Core.Symmetric.Refine
public import Dyson.Core.Symmetric.Blocks

@[expose] public section
noncomputable section
namespace Dyson.Core.Symmetric
open Finset Matrix HalfPlane Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
variable {P D T U V : Finset α} {π τ : Equiv.Perm α} {σ ρ : Spin α} {x y z : α}
variable {s t a b c r q h ε η : ℝ} {k n : ℕ} {L : ℕ} [NeZero L]
open Boxes
variable [DecidableEq ι] {p : Site L → ι} {R : ℕ} {G : Op (Site L)}
variable {J : Finset ι} {d u : ι → ℝ} {A : ι → Op α} {F : Op α}

def gate (J : Finset ι) (d : ι → ℝ) (A : ι → Op α) (i : ι) :=
  if i ∈ J then d i • A i else 1 - d i • A i

def scalar (J : Finset ι) (d u : ι → ℝ) (i : ι) :=
  if i ∈ J then d i * u i else 1 - d i * u i

def gates (J : Finset ι) (d : ι → ℝ) (A : ι → Op α) :=
  block univ (gate J d A)

theorem commute_gate (J : Finset ι) (d : ι → ℝ) (hc : ∀ i, Commute F (A i)) (i : ι) :
    Commute F (gate J d A i) := by
  unfold gate
  split
  · exact (hc i).smul_right _
  · exact (Commute.one_right _).sub_right ((hc i).smul_right _)

theorem commute_gates (J : Finset ι) (d : ι → ℝ) (hc : ∀ i, Commute F (A i)) :
    Commute F (gates J d A) := commute_block fun i _ => commute_gate J d hc i

theorem gates_inv (J : Finset ι) (d : ι → ℝ) (hv : ∀ i, invariant (A i)) :
    invariant (gates J d A) := fun T => (commute_gates J d fun i => (hv i T).symm).symm

theorem block_star (hx : ∀ i, star (A i) = A i) (hc : ∀ i j, Commute (A i) (A j))
    (I : Finset ι) : star (block I A) = block I A := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [block_insert hc hi,star_mul,hx,ih,(commute_block (I := I) (fun j _ => hc i j)).eq]

theorem gates_star (J : Finset ι) (d : ι → ℝ) (hx : ∀ i, (A i).IsHermitian)
    (hc : ∀ i j, Commute (A i) (A j)) :
    star (gates J d A) = gates J d A := by
  apply block_star
  · intro i
    simp only [gate,apply_ite star,star_sub,star_one,star_smul,star_trivial,
      Matrix.star_eq_conjTranspose,(hx i).eq]
  · intro i j
    exact commute_gate J d (fun k => (commute_gate J d (hc k) i).symm) j

theorem gates_eigen (J : Finset ι) (d : ι → ℝ) (he : ∀ i, F * A i = (u i:ℂ) • F) :
    F * gates J d A = ((∏ i, scalar J d u i:ℝ):ℂ) • F := by
  apply block_eigen
  intro i
  simp only [gate,scalar]
  split <;> simp only [mul_sub,mul_one,Matrix.mul_smul,he,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,sub_smul,one_smul,Complex.coe_smul,← smul_smul]

theorem scalar_bound (J : Finset ι) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1/2)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    |∏ i, scalar J d u i| ≤ (∏ i ∈ J, 2 * d i) * Real.exp (-(∑ i, d i * u i)) := by
  have hf (i) : |scalar J d u i| ≤
      (if i ∈ J then 2*d i else 1) * Real.exp (-(d i * u i)) := by
    have hh := Real.add_one_le_exp (-(d i * u i))
    have h0 := mul_nonneg (hd i).1 (hu i).1
    have h1 := mul_le_of_le_one_right (hd i).1 (hu i).2
    unfold scalar
    split
    · rw [abs_of_nonneg h0]
      nlinarith [(hd i).2,mul_le_mul_of_nonneg_left
        (show 1/2 ≤ Real.exp (-(d i*u i)) by linarith [(hd i).2]) (hd i).1]
    · rw [abs_of_nonneg (by linarith [(hd i).2])]
      linarith
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i)).trans_eq ?_
  rw [prod_mul_distrib,← Real.exp_sum,sum_neg_distrib,← Finset.prod_filter]
  simp

end Dyson.Core.Symmetric
