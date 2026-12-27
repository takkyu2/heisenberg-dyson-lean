module
public import Dyson.Core.ReturnEnergy

/-! Heat equation for an arbitrary graph of holes. The edge type may
change at the next forced transport. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Network
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {α E : Type} [Fintype α] [DecidableEq α] [Fintype E]

theorem route_mulVec (σ : Equiv.Perm α) (v : α → ℝ) (i : α) :
    (route σ *ᵥ v) i = v (σ i) := by
  simp [Matrix.mulVec, dotProduct, route]

theorem swap_form (x y : α) (v : α → ℝ) :
    v ⬝ᵥ ((route (Equiv.swap x y) - 1) *ᵥ v) = -(v x - v y)^2 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have he (i : α) :
      v i * ((route (Equiv.swap x y) *ᵥ v) i - v i) =
        (if i = x then v x*(v y-v x) else 0) +
        (if i = y then v y*(v x-v y) else 0) := by
    rw [route_mulVec]
    by_cases h : i = x
    · subst i; by_cases k : x = y <;> simp [k]
    by_cases k : i = y
    · subst i; simp [h]
    simp [h,k,Equiv.swap_apply_of_ne_of_ne h k]
  simp only [dotProduct, Pi.sub_apply, he, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  ring

def laplace (x y : E → α) := generator (fun e => route (Equiv.swap (x e) (y e)))

def net (x y : E → α) (t : ℝ) := exp (t • laplace x y)

def gradient (x y : E → α) (v : α → ℝ) := ∑ e, (v (x e) - v (y e))^2

theorem laplace_form (x y : E → α) (v : α → ℝ) :
    v ⬝ᵥ (laplace x y *ᵥ v) = -gradient x y v := by
  simp only [laplace,generator,Matrix.sum_mulVec,dotProduct_sum,swap_form,sum_neg_distrib,gradient]

theorem net_self (x y : E → α) (t : ℝ) : (net x y t)ᵀ = net x y t := by
  have he (a b : α) : (route (Equiv.swap a b))ᵀ = route (Equiv.swap a b) := by
    ext i j
    simp only [transpose_apply,route,of_apply]
    have hf : Equiv.swap a b j = i ↔ Equiv.swap a b i = j := by
      rw [← Equiv.eq_symm_apply,Equiv.symm_swap,eq_comm]
    simp only [hf]
  simp only [net,← Matrix.exp_transpose, Matrix.transpose_smul, laplace,generator,
    Matrix.transpose_sum, Matrix.transpose_sub, he, Matrix.transpose_one]

theorem net_submarkov (x y : E → α) {t : ℝ} (ht : 0 ≤ t) : Submarkov (net x y t) :=
  (Layer.interval x y t ht).submarkov

theorem net_zero (x y : E → α) : net x y 0 = 1 := by simp [net]

theorem net_deriv (x y : E → α) (t : ℝ) (i j : α) :
    HasDerivAt (fun r => net x y r i j) ((laplace x y * net x y t) i j) t :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (laplace x y) t)

theorem heat_eq (x y : E → α) (v : α → ℝ) (t : ℝ) (i : α) :
    HasDerivAt (fun r => (net x y r *ᵥ v) i)
      ((laplace x y *ᵥ (net x y t *ᵥ v)) i) t := by
  rw [Matrix.mulVec_mulVec]
  exact HasDerivAt.fun_sum (u := univ) (fun j _ => (net_deriv x y t i j).mul_const (v j))

theorem gradient_deriv (x y : E → α) (v : α → ℝ) (t : ℝ) :
    HasDerivAt (fun r => (net x y r *ᵥ v) ⬝ᵥ (net x y r *ᵥ v))
      (-2 * gradient x y (net x y t *ᵥ v)) t := by
  have he := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (heat_eq x y v t i).mul (heat_eq x y v t i)
  rw [Finset.sum_add_distrib] at he
  let w := net x y t *ᵥ v
  change HasDerivAt _ ((laplace x y *ᵥ w) ⬝ᵥ w + w ⬝ᵥ (laplace x y *ᵥ w)) _ at he
  rw [dotProduct_comm _ w, laplace_form] at he
  rw [show -2 * gradient x y w = -gradient x y w + -gradient x y w by ring]
  exact he

theorem dissipate (x y : E → α) (v : α → ℝ) (t : ℝ) :
    2 * (∫ r in (0:ℝ)..t, gradient x y (net x y r *ᵥ v)) =
      v ⬝ᵥ v - (net x y t *ᵥ v) ⬝ᵥ (net x y t *ᵥ v) := by
  have hv (i : α) : Continuous (fun r => (net x y r *ᵥ v) i) :=
    continuous_iff_continuousAt.mpr fun r => (heat_eq x y v r i).continuousAt
  have hc : Continuous (fun r => -2 * gradient x y (net x y r *ᵥ v)) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => ((hv _).sub (hv _)).pow 2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => gradient_deriv x y v r) (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul,net_zero,Matrix.one_mulVec] at he
  linarith

end Dyson.Core.Network
