module
public import Dyson.Core.Packing.Grid
public import Dyson.Core.Packing.Removal

@[expose] public section
noncomputable section
namespace Dyson.Core.Packing
open Finset Matrix Quantum NormedSpace FreeEnergy Angular
open scoped Classical

variable {L B R : ℕ} [NeZero L] [NeZero B] [NeZero R] {s h t a b ε c η : ℝ}

open Boxes
theorem raw (hs : 0 ≤ s) (hh : 0 ≤ h) (hl : R ≤ L) (x : Site L)
    (G : Op (Site L)) (hg : State G) :
    |avg G (torusOp L s h - independent (grid hl x) (torusOp R s 0))| ≤
      h*((L:ℝ)^3/2) + s*(3*((L:ℝ)^3 - (↑(L/R:ℕ):ℝ)^3 * (R:ℝ)^3) +
        6*(↑(L/R:ℕ):ℝ)^3*(R:ℝ)^2) := by
  let f (p : Edge L) := avg G (pair p.1 (tip p))
  let g (p : Labels L R × Edge R) := avg G
    (pair (grid hl x (p.1,p.2.1)) (grid hl x (p.1,tip p.2)))
  have ht := remove (edgeGrid hl x) f g (fun p => swap_bound hg _ _)
  have he : (∑ p, |f (edgeGrid hl x p) - g p|) ≤
      2 * ((↑(L/R:ℕ):ℝ)^3 * 3 * (R:ℝ)^2) := by
    rw [← boundary L R, Finset.mul_sum]
    apply sum_le_sum
    intro p _
    split
    · rw [mul_one]
      exact (abs_sub _ _).trans ((add_le_add (swap_bound hg _ _) (swap_bound hg _ _)).trans_eq
        (by norm_num))
    next hp =>
      rw [show f (edgeGrid hl x p) = g p from by unfold f g; rw [internal hl x p hp]; rfl,
        sub_self,abs_zero,mul_zero]
  have hv : (Fintype.card (Site L) : ℝ) = (L:ℝ)^3 := by rw [volume]; push_cast; rfl
  have ha := total_bound hg
  rw [hv] at ha
  have hh' : avg G (torusOp L s h - independent (grid hl x) (torusOp R s 0)) =
      h*avg G (Mz (Site L)) + s*(∑ i, f i - ∑ i, g i) := by
    simp only [torusOp, exponentOp, independent,copies,map_sub,map_add,map_smul,
      Complex.ofReal_zero,zero_smul,zero_add,map_sum,pack_pair,avg_smul,
      Fintype.sum_prod_type,Finset.mul_sum]
    simp only [f,g,mul_sub,Finset.mul_sum,add_sub_assoc]
  rw [hh']
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg hh]
  refine add_le_add (mul_le_mul_of_nonneg_left ha hh) (mul_le_mul_of_nonneg_left (ht.trans ?_) hs)
  simp only [Edge,Fintype.card_prod,volume,Fintype.card_fin,labels_card]
  push_cast
  linarith

theorem numeric {q r l : ℝ} (hl : 0 ≤ l) (hr : 1 ≤ r) (hq : r ≤ q) (hu : l ≤ (q+1)*r)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hh' : h*r ≤ 1) :
    h*(l^3/2) + s*(3*(l^3-q^3*r^3)+6*q^3*r^2) ≤ q^3*((27*s+4)*r^2) := by
  have hr' : 0 ≤ r := by linarith
  have hq' : 1 ≤ q := hr.trans hq
  have hv : l^3 ≤ ((q+1)*r)^3 := pow_le_pow_left₀ hl hu 3
  have hq2 : (q+1)^3 ≤ q^3+7*q^2 := by nlinarith
  have h₁ : l^3 ≤ q^3*r^3+7*q^3*r^2 := by
    rw [mul_pow] at hv
    nlinarith only [hv,mul_le_mul_of_nonneg_right hq2 (by positivity : 0 ≤ r^3),
      mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ q^2*r^2)]
  have h₂ : l^3 ≤ 8*q^3*r^3 := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ q^3*r^2)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hh,
    mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ q^3*r^2)]

theorem overhead (hs : 0 ≤ s) (hh : 0 ≤ h) (hh' : h*R ≤ 1)
    (hl : R ≤ L) (hl' : R^2 ≤ L) (x : Site L) (G : Op (Site L)) (hg : State G) :
    |avg G (torusOp L s h - independent (grid hl x) (torusOp R s 0))| ≤
      Fintype.card (Labels L R)*((27*s+4)*(R:ℝ)^2) := by
  rw [labels_card,Nat.cast_pow]
  refine (raw hs hh hl x G hg).trans
    (numeric (by positivity) (by exact_mod_cast NeZero.pos R) ?_ ?_ hs hh hh')
  · exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos R)).mpr (by rwa [← sq])
  · have ht := (Nat.lt_mul_div_succ L (NeZero.pos R)).le
    rw [mul_comm] at ht
    exact_mod_cast ht

end Dyson.Core.Packing
