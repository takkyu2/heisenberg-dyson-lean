module
public import Dyson.Core.Polar.Flat

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


theorem geom (h J : ℝ) (n : ℕ) :
    (Real.exp h-1)*(∑ i ∈ range (n+1), Real.exp (h*(J-i))) =
      Real.exp (h*(J+1)) - Real.exp (h*(J-n)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,zero_add,sum_range_one,mul_add,mul_one,Real.exp_add]
    ring
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,sub_mul,one_mul,← Real.exp_add,
      show h+h*(J-↑(n+1)) = h*(J-n) by push_cast; ring]
    ring

theorem weighted_geom (h J : ℝ) (n : ℕ) :
    (Real.exp h-1)*(∑ i ∈ range (n+1), Real.exp (h*(J-i)) * i) =
      (∑ i ∈ range (n+1), Real.exp (h*(J-i))) - (n+1)*Real.exp (h*(J-n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun i => Real.exp (h*(J-i))),mul_add,ih,
      ← mul_assoc (Real.exp h-1) _ (↑(n+1):ℝ),sub_mul,one_mul,← Real.exp_add,
      show h+h*(J-↑(n+1)) = h*(J-n) by push_cast; ring]
    push_cast
    ring

theorem expected_gap (h J : ℝ) (n : ℕ) :
    h*(∑ i ∈ range (n+1), Real.exp (h*(J-i)) * i) ≤
      ∑ i ∈ range (n+1), Real.exp (h*(J-i)) := by
  apply (mul_le_mul_of_nonneg_right (show h ≤ Real.exp h-1 by linarith [Real.add_one_le_exp h])
    (sum_nonneg fun i (_: i ∈ range (n+1)) =>
      mul_nonneg (Real.exp_pos (h*(J-i))).le (Nat.cast_nonneg (α:=ℝ) i))).trans
  rw [weighted_geom]
  exact sub_le_self _ (by positivity)

theorem Flat.test {f : ℝ → ℝ → ℝ} (hf : Flat L s f) (r : ℝ)
    (hn : joint L s r (radius r) ≠ 0) (g : ℝ → ℝ) :
    ∃ n : ℕ, (n:ℝ) = 2*radius r ∧
      (∑ q ∈ levels L, g q * f r q) =
      (∑ i ∈ range (n+1), g (radius r-i)) * f r (radius r) := by
  obtain ⟨n,he,ht⟩ := top_sum L s r g hn
  refine ⟨n,he,?_⟩
  let u := f r (radius r) / joint L s r (radius r)
  calc
    _ = u * (∑ q ∈ levels L, g q * joint L s r q) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [hf.factor r q,mul_left_comm]
    _ = _ := by rw [levels,ht,mul_left_comm,show u * _ = _ from (hf.factor r _).symm]

theorem Flat.empty {f : ℝ → ℝ → ℝ} (hf : Flat L s f)
    (hn : joint L s r (radius r) = 0) (q : ℝ) : f r q = 0 := by
  rw [hf.factor r q,hn,div_zero,zero_mul]

theorem Flat.gap {f : ℝ → ℝ → ℝ} (hf : Flat L s f) (r h : ℝ) (hp : ∀ q, 0 ≤ f r q) :
    h * (∑ q ∈ levels L, (Real.exp (h*q) * (radius r-q)) * f r q) ≤
      ∑ q ∈ levels L, Real.exp (h*q) * f r q := by
  by_cases hn : joint L s r (radius r) = 0
  · simp [hf.empty hn]
  obtain ⟨n,he,ht⟩ := hf.test r hn (fun q => Real.exp (h*q)*(radius r-q))
  obtain ⟨k,hk,hu⟩ := hf.test r hn (fun q => Real.exp (h*q))
  have hnk : k = n := by exact_mod_cast hk.trans he.symm
  subst k
  simp only [ht,hu,sub_sub_cancel,← mul_assoc h _ (f r _)]
  exact mul_le_mul_of_nonneg_right (expected_gap h (radius r) n) (hp _)

end Dyson.Core.Polar
