module
public import Dyson.Core.Window.Edges

@[expose] public section
noncomputable section
namespace Dyson.Core.Window
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [Fintype ι] [DecidableEq ι]
variable {P U W A B H F : Mat α} {s t a b c r q h ε η z : ℝ} {k n m : ℕ} {L : ℕ} [NeZero L]
variable {I J T : Finset ι} {i : ι}
open Boxes
variable {p : Site L → ι} {R C : ℕ} {d : ι → ℝ} {δ : ℝ}

theorem prod_estimate (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ S ∈ univ.powerset, ∏ i ∈ S, d i) ≤ Real.exp (∑ i, d i) := by
  rw [Real.exp_sum]
  refine le_trans ?_ (Finset.prod_le_prod₀ (f := fun i => d i + 1)
    (fun i _ => add_nonneg (hd i) zero_le_one) (fun i _ => Real.add_one_le_exp (d i)))
  simp [prod_add]

theorem weighted (hδ : 0 ≤ δ) (hs : 0 ≤ 1/2 + Dyson.Core.m s - ε) (L : ℕ) [NeZero L] (k : ℕ) :
    (∑ r ∈ radiiSq (Site L), attenuation L k δ r * spinSquaredLaw L s r) ≤
    Real.exp (-(δ*(L:ℝ)^3*(1/2 + Dyson.Core.m s - ε)^k)) + Layers.radiusTail L s ε := by
  let u := Real.exp (-(δ*(L:ℝ)^3*(1/2 + Dyson.Core.m s - ε)^k))
  have he : u = ∑ r ∈ radiiSq (Site L), u * spinSquaredLaw L s r := by
    rw [← Finset.mul_sum,sphere_weight_total,mul_one]
  change _ ≤ u + _
  rw [he,Layers.radiusTail,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  have hn := sphere_weight_nonneg L s r
  split
  · have h1 : 1 ≤ (L:ℝ)^3 := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L))
    have h0 : 0 ≤ 1/2 + radius r / (L:ℝ)^3 := by
      have he : -(1/2) ≤ radius r / (L:ℝ)^3 := by
        rw [le_div_iff₀ (volume_pos L),radius]
        linarith [Real.sqrt_nonneg (1+4*r)]
      linarith
    have hu : attenuation L k δ r ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))
    exact (mul_le_of_le_one_left hn hu).trans (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le hn))
  next h =>
    rw [add_zero]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ?_ k) (by positivity)))) hn
    linarith [(abs_le.mp (le_of_not_gt h)).1]

def emptySpin (p : Site L → ι) (a : ℝ) (J : Finset ι) :=
  exp (a • (full L - missing (touch p) spin J))

def insertion (p : Site L → ι) (k : ℕ) (a s : ℝ) (d : ι → ℝ) :=
  choose (boxes p k) d (emptySpin p a) univ * exp ((s-a) • full L)

theorem insert_sum (p : Site L → ι) (k : ℕ) (a s : ℝ) (d : ι → ℝ) :
    insertion p k a s d =
    ∑ J ∈ univ.powerset, ∑ r ∈ radiiSq (Site L), Dyson.Core.Symmetric.cap p k J d r *
      contacts (touch p) spin (full L) a J * exp ((s-a) • full L) := by
  rw [insertion,expand (boxes_disjoint p k),Finset.sum_mul]
  simp only [Dyson.Core.Symmetric.cap,← Finset.sum_mul,← Finset.mul_sum,sphere_sum,mul_one]
  rfl

theorem insertion_bound (hp : Frame R p) (hh : ∀ i, (cell p i).card ≤ C) (hz : 1 ≤ z)
    (hm : 0 < m) (ha : 0 ≤ a) (hs : s = ((m:ℝ)+1)*a)
    (hδ : 0 < δ) (hd : ∀ i, d i = δ * Dyson.Core.Symmetric.count p i) (hl : ∀ i, d i ≤ 1/2)
    (he : 0 ≤ 1/2 + Dyson.Core.m s - ε) (k : ℕ) :
    (trace (insertion p k a s d)).re / trExp (torusOp L s 0) ≤
    Real.exp (2*cost a (6*C) z * δ * (L:ℝ)^3) *
    (Real.exp (-(δ*(L:ℝ)^3*(1/2 + Dyson.Core.m s - ε)^k)) + Layers.radiusTail L s ε) := by
  rw [insert_sum]
  simp only [trace_sum,Complex.re_sum,Finset.sum_div]
  refine le_trans (sum_le_sum fun J _ => sum_le_sum fun r _ =>
    hit_estimate hp hh hz hm ha hs hδ hd hl J k r) ?_
  let y := fun i => 2*d i*cost a (6*C) z
  have hy (i) : 0 ≤ y i := by
    unfold y cost
    rw [hd,Dyson.Core.Symmetric.count]
    have : 0 < z := by linarith
    positivity
  have hu : ∑ i, y i = 2*cost a (6*C) z * δ * (L:ℝ)^3 := by
    rw [← counts p,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by unfold y; rw [hd]; ring
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul,← hu]
  exact mul_le_mul (prod_estimate y hy) (weighted hδ.le he L k)
    (sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sphere_weight_nonneg L s r))
    (Real.exp_pos _).le

end Dyson.Core.Window
