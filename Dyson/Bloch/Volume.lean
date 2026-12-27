module
public import Dyson.Bloch.Power
public import Dyson.Core.Geometry.Project
public import Dyson.Core.Dilute.Positive

@[expose] public section
noncomputable section
namespace Dyson.Bloch
open Dyson.Core Dyson.Core.Quantum Finset Matrix

open Filter Topology

def ptr (x : Cubic.Site) : Geometry.Point := ![x.1,x.2.1,x.2.2]
def reduce (L : ℕ) (x : Cubic.Site) := Geometry.proj L (ptr x)

theorem reduce_add (L : ℕ) (x y : Cubic.Site) :
    reduce L (x+y) = reduce L x + reduce L y := by
  have he : ptr (x+y) = ptr x + ptr y := by funext i; fin_cases i <;> rfl
  rw [reduce,he,map_add]; rfl

theorem reduce_sub (L : ℕ) (x y : Cubic.Site) :
    reduce L (x-y) = reduce L x - reduce L y := by
  have he : ptr (x-y) = ptr x - ptr y := by funext i; fin_cases i <;> rfl
  rw [reduce,he,map_sub]; rfl

@[simp] theorem reduce_zero (L : ℕ) : reduce L 0 = 0 := by
  rw [reduce,show ptr 0 = 0 by funext i; fin_cases i <;> rfl,map_zero]

theorem reduce_step (L : ℕ) :
    reduce L Cubic.e₁ = unitStep L 0 ∧ reduce L Cubic.e₂ = unitStep L 1 ∧
      reduce L Cubic.e₃ = unitStep L 2 := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [reduce,Geometry.proj,ptr,Cubic.e₁,Cubic.e₂,Cubic.e₃,unitStep,Pi.single_apply]

theorem reduce_faithful (x : Cubic.Site) :
    ∀ᶠ L in atTop, reduce L x = 0 ↔ x = 0 := by
  let n := x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs
  have hn : Geometry.near 0 (ptr x) n := by
    have ha := le_abs_self x.1
    have hb := neg_le_abs x.1
    have hc := le_abs_self x.2.1
    have hd := neg_le_abs x.2.1
    have he := le_abs_self x.2.2
    have hf := neg_le_abs x.2.2
    intro i; fin_cases i <;> simp [ptr,n] <;> omega
  filter_upwards [eventually_gt_atTop (2*n)] with L hL
  constructor
  · intro hx
    have he := Geometry.lift_square hn (Geometry.near_self 0 n) (by omega : n+n < L)
      (hx.trans (map_zero (Geometry.proj L)).symm)
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))
  · intro h; rw [h,reduce_zero]

theorem finite_walk (n : ℕ) (x : Cubic.Site) :
    ∀ᶠ m in atTop, (walk (side m)^n) (reduce (side m) x) 0 = Thermal.discrete n x := by
  induction n generalizing x with
  | zero =>
    filter_upwards [Dilute.side_top.eventually (reduce_faithful x)] with m hm
    simp [Matrix.one_apply,hm,Thermal.discrete,Cubic.delta]
  | succ n ih =>
    filter_upwards [ih (x+Cubic.e₁),ih (x-Cubic.e₁),ih (x+Cubic.e₂),ih (x-Cubic.e₂),
      ih (x+Cubic.e₃),ih (x-Cubic.e₃)] with m a b c d e f
    obtain ⟨h1,h2,h3⟩ := reduce_step (side m)
    simp only [reduce_add,reduce_sub,h1,h2,h3] at a b c d e f
    rw [walk_power,show Thermal.discrete (n+1) = Thermal.move (Thermal.discrete n)
      from Function.iterate_succ_apply' _ _ _]
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
      Finset.univ_eq_empty,Finset.sum_empty,a,b,c,d,e,f,Thermal.move,Cubic.six]
    ring

theorem kernel_limit {t : ℝ} (ht : 0 ≤ t) (x : Cubic.Site) :
    Tendsto (fun n => kernel (side n) t (reduce (side n) x) 0) atTop (𝓝 (Thermal.heat t x)) := by
  simp only [← (kernel_poisson t _ _).tsum_eq,← (Thermal.heat_poisson ht _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (Clock.poisson_hasSum 6 t).summable ?_ ?_
  · intro k
    exact tendsto_const_nhds.congr' ((finite_walk k x).mono fun m hm => congrArg (Clock.poisson 6 t k * ·) hm.symm)
  · apply Eventually.of_forall
    intro n k
    have hu := (walk_markov (side n)).pow k
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Clock.poisson_nonnegative (by norm_num) ht k),
      Real.norm_eq_abs,abs_of_nonneg (hu.nonneg _ _)]
    exact mul_le_of_le_one_right (Clock.poisson_nonnegative (by norm_num) ht k) (hu.le_one _ _)

theorem heat_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => torHeat (side n) t) atTop (𝓝 (Thermal.heat t 0)) := by
  simpa only [torHeat,reduce_zero] using kernel_limit ht 0

end Dyson.Bloch
