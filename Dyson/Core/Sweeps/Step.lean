module
public import Dyson.Core.Sweeps.Gates

/-! Exact variance lost in one unobserved swap. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {p : ℝ}

theorem mix_loss (p : ℝ) (i j : α) (v : α → ℝ) :
    norm2 v - norm2 (mixSwap p i j *ᵥ v) = 2*p*(1-p)*(v i-v j)^2 := by
  let σ := Equiv.swap i j
  let w := route σ *ᵥ v
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [dotProduct,w,route_mulVec,Equiv.sum_comp σ (fun x => v x * v x)]
  have he := swap_form i j v
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at he
  change v ⬝ᵥ w - v ⬝ᵥ v = _ at he
  have hm : mixSwap p i j *ᵥ v = (1-p) • v + p • w := by
    rw [mixSwap,blend,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [hm,norm2,norm2]
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm w v,hw]
  linear_combination 2*p*(p-1)*he

omit [Fintype α] [DecidableEq α] in
theorem range_diff {v : α → ℝ} (hv : Bounded v) (i j : α) : |v i-v j| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(hv i).1,(hv i).2,(hv j).1,(hv j).2]

variable {L : ℕ} [NeZero L] {B : Finset (Site L)}
variable {v w : Site L → ℝ} {e : Edge L}

omit [NeZero L] in
theorem edge_le (hv : Bounded v) : edgeEnergy B v e ≤ 1 := by
  unfold edgeEnergy
  split
  · simpa using pow_le_pow_left₀ (abs_nonneg _) (range_diff hv e.1 (tip e)) 2
  · exact zero_le_one

omit [NeZero L] in
theorem edge_diff (hp : 0 ≤ p) (hv : Bounded v) (hw : Bounded w)
    (h : ∀ i, |w i - v i| ≤ p) (e : Edge L) :
    edgeEnergy B v e ≤ edgeEnergy B w e + 4*p := by
  unfold edgeEnergy
  split
  · let d := v e.1 - v (tip e)
    let f := w e.1 - w (tip e)
    have hd : |d-f| ≤ 2*p := by
      rw [abs_le]
      dsimp [d,f]
      constructor <;> linarith [(abs_le.mp (h e.1)).1,(abs_le.mp (h e.1)).2,
        (abs_le.mp (h (tip e))).1,(abs_le.mp (h (tip e))).2]
    have hs := (abs_add_le d f).trans (add_le_add (range_diff hv _ _) (range_diff hw _ _))
    have hb := mul_le_mul hd hs (abs_nonneg _) (by positivity)
    rw [← abs_mul,mul_comm (d-f),← sq_sub_sq] at hb
    change d^2 ≤ f^2+_
    linarith [le_abs_self (d^2-f^2)]
  · linarith

def quiet (p : ℝ) (B : Finset (Site L)) (e : Edge L) : M (Site L) :=
  pick p e.1 (tip e) B false

omit [NeZero L] in
theorem quiet_self : (quiet p B e)ᵀ = quiet p B e := pick_transpose _ _ _ _

theorem quiet_flow (hp : p ∈ Set.Icc (0:ℝ) 1) (B : Finset (Site L)) (e : Edge L) :
    Flow B B (quiet p B e) := by
  simpa [Trial.next,Trial.swap,Trial.bit,toss,move,Exposure.image,quiet] using!
    (pick_env hp e.1 (tip e)).flow B false

theorem quiet_diff (hp : 0 ≤ p) (hv : Bounded v) (i : Site L) :
    |(quiet p B e *ᵥ v) i - v i| ≤ p := by
  by_cases h : Disjoint B {e.1,tip e}
  · rw [quiet,pick,ite_eq_left h,mixSwap,blend,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,route_mulVec,
      smul_eq_mul,smul_eq_mul]
    rw [show (1-p)*v i+p*v (Equiv.swap e.1 (tip e) i)-v i =
      p*(v (Equiv.swap e.1 (tip e) i)-v i) by ring,abs_mul,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (range_diff hv _ _)
  · simpa [quiet,pick,h] using hp

theorem quiet_loss (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    p * edgeEnergy B v e ≤ norm2 v - norm2 (quiet p B e *ᵥ v) := by
  by_cases h : Disjoint B {e.1,tip e}
  · rw [quiet,pick,ite_eq_left h,mix_loss,edgeEnergy,ite_eq_left ((disj _ _).mp h)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · simp [quiet,pick,h,edgeEnergy,mt (disj _ _).mpr h]

end Dyson.Core.Sweeps
