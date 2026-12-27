module
public import Dyson.Core.MeasureSpin.Moment
public import Dyson.Core.MeasureSpin.Translation

@[expose] public section
noncomputable section
namespace Dyson.Core.MeasureSpin
open Finset Matrix HalfPlane Pin Angular Quantum Dilute
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ} [NeZero L] {s z q : ℝ} {f : Site L → ℝ}
variable {P B D : Finset (Site L)}
variable {a : Bool}
open Exposure Bridge
variable {R m : ℕ} {b : ℝ} {U : Finset (Finset (Site L))}

def indicator (π : Equiv.Perm α) (S : Finset α) (σ : Spin α) : ℝ :=
  if Disjoint S (down σ) ∧ paint (plain π) σ = σ then 1 else 0

theorem charge_sum (π : Equiv.Perm α) (S : Finset α) (i : α) :
    ∑ σ, indicator π S σ * charge (σ i) = if Blocked π S i then 0 else factor π S := by
  have he : (∑ σ, indicator π S σ * charge (σ i)) = 2*factor π (insert i S)-factor π S := by
    rw [spin_factor,spin_factor,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [indicator,disjoint_insert_left]
    cases h : σ i
    · simp [down,h,charge]
    simp [down,h,charge]
    split
    next H => norm_num [H]
    next H => norm_num [H]
  rw [he]
  have hf := factor_insert π S i
  split_ifs at hf ⊢ <;> linarith

theorem draw_spin (π : Equiv.Perm α) (z : ℝ) (σ : Spin α) :
    ∑ S, draw z univ S * indicator π S σ = intensity false π z σ := by
  by_cases h : paint (plain π) σ = σ
  · simpa [indicator,h,intensity,mul_ite,powerset_univ] using
      draw_avoid z (univ : Finset α) (down σ)
  simp [indicator,h,intensity]

def restrictTo (D : Finset α) (f : α → ℝ) (i : α) := if i ∈ D then f i else 0

theorem restrict_eq (D : Finset α) (f : α → ℝ) (σ : Spin α) :
    2*Df (restrictTo D f) σ = ∑ i ∈ D, f i * charge (σ i) := by
  simp only [Df,restrictTo,ite_mul,zero_mul,← sum_filter]
  simp; ring

theorem conditional (π : Equiv.Perm (Site L)) (S D : Finset (Site L)) (f : Site L → ℝ) :
    factor π S * |∑ i ∈ D, masked (covered (S,π)) f i| ≤
      ∑ σ, indicator π S σ * (2*|Df (restrictTo D f) σ|) := by
  have he : factor π S * (∑ i ∈ D, masked (covered (S,π)) f i) =
      ∑ σ, indicator π S σ * (2*Df (restrictTo D f) σ) := by
    simp only [Finset.mul_sum,restrict_eq]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    have hx : ∑ σ, indicator π S σ * (f i*charge (σ i)) =
        f i * ∑ σ, indicator π S σ * charge (σ i) :=
      by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hx,charge_sum]
    simp only [masked,covered,captured,mem_filter,mem_univ,true_and,empty_union]
    split <;> ring
  rw [← abs_of_pos (factor_pos π S),← abs_mul,he]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  refine sum_congr rfl fun σ _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by unfold indicator; split <;> norm_num),abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem conditional_mean (hs : 0 ≤ s) (hz : z ∈ Set.Icc (0:ℝ) 1) (f : Site L → ℝ)
    (D : Finset (Site L)) :
    average (heat L s) z (fun m => |∑ i ∈ D, masked (covered m) f i|) ≤
      ∑ σ, density false s z σ * (2*|Df (restrictTo D f) σ|) := by
  rw [expand false s z (fun σ => 2*|Df (restrictTo D f) σ|),average,heat_weight,
    Fintype.sum_prod_type,sum_comm]
  apply div_le_div_of_nonneg_right _ (base_pos L hs hz).le
  refine sum_le_sum fun π _ => ?_
  have he := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (conditional π S D f)
      (mul_nonneg (prior_pos hs π) (draw_nonneg hz univ S))
  apply le_trans _ (he.trans_eq _)
  · refine sum_le_sum fun S _ => le_of_eq ?_
    simp only [softWeight,empty_union]; ring
  simp only [← mul_assoc]
  simp only [mul_assoc (priorPerm L s π),← Finset.mul_sum (a := priorPerm L s π)]
  congr 1
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,draw_spin]

end Dyson.Core.MeasureSpin
