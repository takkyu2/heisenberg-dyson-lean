module
public import Dyson.Contact.Diagonal

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

def weight (s u : ℝ) := s*(Real.cosh (2*u)-1)

def tax (s : ℝ) (V : Edge L → ℝ) (σ : Spin (Site L)) :=
  ∑ e, weight s (V e)*diff e.1 (tip e) σ

theorem weight_nn (hs : 0 ≤ s) (u : ℝ) : 0 ≤ weight s u :=
  mul_nonneg hs (sub_nonneg.mpr (Real.one_le_cosh _))

theorem price (s : ℝ) (V : Edge L → ℝ) :
    budget s V = ∑ e, weight s (V e) := Finset.mul_sum ..

theorem tax_range (hs : 0 ≤ s) (V : Edge L → ℝ) (σ : Spin (Site L)) :
    tax s V σ ∈ Set.Icc (0:ℝ) (budget s V) := by
  rw [price]
  exact ⟨sum_nonneg fun e _ => mul_nonneg (weight_nn hs _) (one_nn _),
    sum_le_sum fun e _ => mul_le_of_le_one_right (weight_nn hs _) (one_le _)⟩

theorem sparse (hs : 0 ≤ s) (hb : budget s V ≤ 1) (hc : 0 ≤ C)
    (hp : ∀ i, avoidProb L s h i ≤ C) :
    ∑ σ : Spin (Site L), spinLaw s h σ * tax s V σ ≤ C := by
  simp only [tax,Finset.mul_sum,mul_left_comm (spinLaw _ _ _) (weight ..)]
  rw [sum_comm]
  apply le_trans (b:=budget s V * C) _ (mul_le_of_le_one_left hc hb)
  rw [price,Finset.sum_mul]
  apply sum_le_sum;intro e _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_nn hs _)
  exact (down_le hs h ..).trans (by linarith only [hp e.1,hp (tip e)])

theorem cap (ht : t ∈ Set.Icc (0:ℝ) 1) : Real.exp t ≤ 1 + Real.exp 1 * t := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_pos t).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) ht.1]

theorem cheap (hs : 0 ≤ s) (hb : budget s V ≤ 1) (hc : 0 ≤ C)
    (hp : ∀ i, avoidProb L s h i ≤ C) :
    ∑ σ : Spin (Site L), spinLaw s h σ * exp (tax s V σ) ≤ 1+exp 1*C := by
  apply le_trans _ (add_le_add (spinLaw_total (L:=L) hs h).le
    (mul_le_mul_of_nonneg_left (sparse hs hb hc hp) (exp_pos _).le))
  rw [Finset.mul_sum,← sum_add_distrib];apply sum_le_sum;intro σ _
  have ha := tax_range hs V σ
  apply (mul_le_mul_of_nonneg_left (cap ⟨ha.1,ha.2.trans hb⟩) (spinLaw_pos hs h σ).le).trans_eq
  ring

end Dyson.Contact
