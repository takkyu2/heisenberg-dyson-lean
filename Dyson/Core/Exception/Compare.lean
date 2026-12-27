module
public import Dyson.Core.Exception.Circular

@[expose] public section
noncomputable section
namespace Dyson.Core.Exception
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Arc Filter Topology Revelation Dilute
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α Ω ι : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {a : Lift α} {B D : Finset α} {i j : α} {z w p s h c x : ℝ}
variable {L n k : ℕ} [NeZero L]

theorem square_lt (hz : z ∈ Set.Ico (0:ℝ) 1) : z^2 ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_lt_one₀ hz.1 hz.2 (by decide)⟩

theorem one_compare (hz : z ∈ Set.Ico (0:ℝ) 1) (x y : ℝ) :
    (z^2*x - (z-z^2)*y)^2 ≤ z^2*x^2+(1-z^2)*y^2 := by
  have h₁ := hz.1
  have h₂ := sub_nonneg.mpr hz.2.le
  have h₃ : 0 ≤ 1+z-z^2 := by linarith [(square_lt hz).2]
  linear_combination z^3*(1-z)*sq_nonneg (x+y) + z^2*(1-z)*sq_nonneg x +
    (1-z)*(1+z-z^2)*sq_nonneg y

theorem norm_compare (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) :
    (∑ i, Arc.potential (z^2) (raw a B) i ^ 2) ≤ 4*∑ i, Arc.potential z (raw a B) i ^ 2 := by
  let f := Arc.potential (z^2) (raw a B)
  let g := Arc.potential z (raw a B)
  let v := fun i => f i - g i
  have he (i : α) : v i = z^2*v (a.perm i) - (z-z^2)*g (a.perm i) := by
    unfold v f g
    linear_combination link (square_lt hz) hb i - link hz hb i
  have ht : (∑ i, v i^2) ≤ ∑ i, g i^2 := by
    have hu := Finset.sum_le_sum (s:=univ) fun i _ =>
      (congrArg (· ^ 2) (he i)).le.trans (one_compare hz _ _)
    simp only [sum_add_distrib,← Finset.mul_sum,
      Equiv.sum_comp a.perm (fun i => v i^2),Equiv.sum_comp a.perm (fun i => g i^2)] at hu
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (square_lt hz).2)
    linarith
  calc
    _ ≤ ∑ i, (2*v i^2+2*g i^2) := sum_le_sum fun i _ => by
      change f i^2 ≤ _
      dsimp only [v]
      nlinarith [sq_nonneg (f i-2*g i)]
    _ ≤ 4*∑ i, g i^2 := by rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum];linarith

theorem compare (hz : z ∈ Set.Ico (0:ℝ) 1) (hb : Closed a B) :
    gain (z^2) (raw a B) ≤ 8 * gain z (raw a B) := by
  rw [cost (square_lt hz) hb,cost hz hb]
  refine (mul_le_mul (show 1-(z^2)^2 ≤ 2*(1-z^2) by nlinarith [sq_nonneg (1-z^2)])
    (norm_compare hz hb) (sum_nonneg fun _ _ => sq_nonneg _) (by linarith [(square_lt hz).2])).trans ?_
  exact le_of_eq (by ring)

end Dyson.Core.Exception
