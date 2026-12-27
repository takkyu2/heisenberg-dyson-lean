module
public import Dyson.Core.Sweeps.Weight

/-! Comparison under a cyclic weight, with neither independence
nor a Markov property under the tilted measure. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports
open scoped Classical
local infixl:70 " ▷ " => Exposure.follow

variable {α Ω Ψ ι : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype Ψ]
variable {a : Trial α Ω} {d : Trial α Ψ} {f : Ω → ℝ} {g : Ψ → ℝ} {c c' : ℝ}

theorem limitAt.left (h : limitAt a f c) (d : Trial α Ψ) :
    limitAt (a.seq d) (fun r => f r.1) c := by
  intro b
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,
    Finset.sum_comm (f := fun r s => rate (a.seq d) b (r,s)),Finset.sum_mul]
  refine sum_le_sum fun s _ => ?_
  simp only [rate_left,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (d.pos s)

theorem limitAt.right (h : limitAt d g c') (a : Trial α Ω) :
    limitAt (a.seq d) (fun r => g r.2) c' := by
  intro b
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_le_sum fun r _ => ?_
  simp only [rate_right,mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) (a.pos r)

theorem limitAt.mul (h : limitAt a f c) (k : limitAt d g c')
    (hf : ∀ r, 0 ≤ f r) (hc : 0 ≤ c') :
    limitAt (a.seq d) (fun r => f r.1 * g r.2) (c*c') := by
  intro b
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.left d b) hc)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_le_sum fun r _ => ?_
  have he := k.scale (hf r) (b ▷ a.wire r)
  simp only [rate_right,mul_assoc,← Finset.mul_sum]
  rw [← Finset.sum_mul,mul_assoc (∑ i, rate d _ i)]
  exact mul_le_mul_of_nonneg_left he (a.pos r)

theorem limitAt.sum (s : Finset ι) (f : ι → Ω → ℝ) (g : ι → ℝ)
    (h : ∀ i, limitAt a (f i) (g i)) :
    limitAt a (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, g i) := by
  intro b
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_le_sum fun i _ => h i b

theorem limitAt.assess_le (h : limitAt a f c) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (P : Finset α) : assess a z P (fun r _ => f r) ≤ c := by
  rw [assess,div_le_iff₀ (zero_lt_one.trans_le (count_one a P hz)),mul_comm]
  simp only [Ports.count,roll,mul_one,Finset.mul_sum,Finset.sum_mul,extra_extra]
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun S _ => ?_
  have he := mul_le_mul_of_nonneg_left (h (stop (P ∪ S))) (draw_nonneg hz univ S)
  simp only [rate,Finset.sum_mul,Finset.mul_sum] at he
  simpa only [extra,mul_left_comm,mul_comm,mul_assoc] using he

def MLimit (a : Trial α Ω) (K : Ω → M α) (U : M α) :=
  ∀ i j, limitAt a (fun r => K r i j) (U i j)

theorem MLimit.mul {K : Ω → M α} {J : Ψ → M α} {U V : M α}
    (h : MLimit a K U) (k : MLimit d J V)
    (hp : ∀ r i j, 0 ≤ K r i j) (hq : ∀ i j, 0 ≤ V i j) :
    MLimit (a.seq d) (fun r => K r.1 * J r.2) (U * V) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact limitAt.sum _ _ _ fun l => (h i l).mul (k l j) (fun r => hp r _ _) (hq _ _)

theorem MLimit.one (a : Trial α Ω) : MLimit a (fun _ => 1) 1 :=
  fun _ _ => limitAt.const a _

end Dyson.Core.Sweeps
