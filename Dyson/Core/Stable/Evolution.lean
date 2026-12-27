module
public import Dyson.Core.Submarkov

/-! Lifting the clock to a finite state space, including the full
permutation state. No rank-one condition is needed for this step. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {α E : Type} [Fintype α] [DecidableEq α] [Fintype E]

theorem power_words (X : E → M α) (n : ℕ) :
    (∑ e, X e)^n = ∑ w : Fin n → E, ordered X n w := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp
      (fun w => ordered X (n+1) w), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [ordered,Fin.consEquiv]

theorem exp_scalar (r : ℝ) : exp (r • (1 : M α)) = Real.exp r • (1 : M α) := by
  let φ : ℝ →ₐ[ℝ] M α := Algebra.ofId ℝ _
  have he (t : ℝ) : φ t = t • (1 : M α) := Algebra.algebraMap_eq_smul_one _
  rw [Real.exp_eq_exp_ℝ,← he,← he]
  exact (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional r).symm

theorem exp_generator (X : E → M α) (s : ℝ) :
    exp (s • generator X) = vacuum E s • exp (s • ∑ e, X e) := by
  have he : s • generator X = (-(Fintype.card E*s : ℝ)) • (1 : M α) + s • ∑ e, X e := by
    rw [generator, Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,neg_smul,mul_comm s,sub_eq_neg_add]
  rw [he, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    exp_scalar,Matrix.smul_mul,Matrix.one_mul]
  rfl

theorem generator_sum (X : E → M α) (s : ℝ) (i j : α) :
    HasSum (fun n : ℕ => wordWeight E s n *
      ∑ w : Fin n → E, ordered X n w i j) (exp (s • generator X) i j) := by
  let φ := Matrix.entryLinearMap ℝ ℝ i j
  have he := ((exp_series_hasSum_exp' (𝕂 := ℝ) (s • ∑ e, X e)).map
    φ φ.continuous_of_finiteDimensional).mul_left (vacuum E s)
  rw [exp_generator,Matrix.smul_apply,smul_eq_mul]
  convert he using 1 <;> try rfl
  funext n
  simp only [Function.comp_apply,smul_pow,map_smul,smul_eq_mul,power_words,map_sum]
  change _ = vacuum E s * (_ * (_ * ∑ w : Fin n → E, ordered X n w i j))
  unfold wordWeight
  ring

theorem generator_entry (X : E → M α) (s : ℝ) (i j : α) :
    exp (s • generator X) i j = clock X s (fun A => A i j) :=
  (generator_sum X s i j).tsum_eq.symm

theorem generator_row {X : E → M α} (h : ∀ e, Routing (X e)) {s : ℝ} (hs : 0 ≤ s)
    (i : α) (f : α → ℝ) :
    ∑ j, exp (s • generator X) i j * f j =
      clock X s (fun A => ∑ j, A i j * f j) := by
  have hp := prior_clock h hs
  rw [hp.sum Finset.univ (fun j A => A i j * f j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [generator_entry,mul_comm _ (f j),hp.scale]

theorem generator_row_sum {X : E → M α} (h : ∀ e, Routing (X e)) {s : ℝ} (hs : 0 ≤ s)
    (i : α) (f : α → ℝ) :
    HasSum (fun ω : History E => prior s ω * ∑ j, ordered X ω.1 ω.2 i j * f j)
      (∑ j, exp (s • generator X) i j * f j) := by
  rw [generator_row h hs]
  exact clock_sum h hs _

end Dyson.Core.Network
