module
public import Dyson.Core.Polar.Sum

@[expose] public section
noncomputable section
namespace Dyson.Core.Polar
open Finset Matrix Dyson.Core.Symmetric Angular Quantum FreeEnergy Filter Topology NormedSpace Dyson.Core.Vector Curvature
open scoped Classical

set_option linter.unusedSectionVars false
open Layers (Sharp)
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L j k n : ℕ} [NeZero L] {s r q h t c ε η J x y δ : ℝ}


def Flat (L : ℕ) [NeZero L] (s : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∀ r q, f r q = if joint L s r q = 0 then 0 else f r (radius r)

theorem kS_flat (L : ℕ) [NeZero L] (hs : 0 ≤ s) : Flat L s (kS L s) := by
  intro r q
  split
  · next h => exact (k_zero hs h).2.2
  next h =>
    have hg := joint_support L s r q h
    obtain ⟨_,_,⟨n,hn,_⟩,_⟩ := ladder_classification (joint_shift L s r)
      (joint_bound L s r) h
    have he (k : ℕ) (hk : k ≤ n) : kS L s r (q+k) = kS L s r q := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc,← kS_shift L hs,ih (by omega)]
        have ha : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
        have hb := (abs_le.mp hg.1).1
        rw [w,hg.2.2.1,show radius r*(radius r+1)-(q+k)*(q+k+1) =
          (radius r-(q+k))*(radius r+(q+k)+1) by ring]
        exact mul_ne_zero (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    rw [← hn,he n le_rfl]

theorem joint_flat (L : ℕ) [NeZero L] (s : ℝ) : Flat L s (joint L s) := by
  intro r q
  split
  · assumption
  next h => exact (joint_support L s r q h).2.2.2.symm

theorem load_flat (L : ℕ) [NeZero L] (hs : 0 ≤ s) : Flat L s (load L s) := by
  intro r q
  unfold load
  rw [kS_flat L hs r q]
  split
  · next hz => rw [hz,mul_zero,sub_zero]
  next h => rw [(joint_support L s r q h).2.2.2]

theorem high_flat (L : ℕ) [NeZero L] (s : ℝ) : Flat L s (high L s) := by
  intro r q
  unfold high
  split
  · rfl
  next h => rw [(joint_support L s r q h).2.2.2,ite_eq_right h]

theorem high_bound (L : ℕ) [NeZero L] (hs : 0 ≤ s) (r q : ℝ) :
    |high L s r q| ≤ load L s r q := by
  rw [high,load_flat L hs r q]
  split
  · simp
  exact (load_bounds L hs _ _).2.1

theorem Flat.factor {f : ℝ → ℝ → ℝ} (hf : Flat L s f) (r q : ℝ) :
    f r q = f r (radius r) / joint L s r (radius r) * joint L s r q := by
  rw [hf r q]
  split
  · next h => rw [h,mul_zero]
  next h => rw [(joint_support L s r q h).2.2.2,div_mul_cancel₀ _ h]

theorem Flat.sum {f : ℝ → ℝ → ℝ} (hf : Flat L s f) (r : ℝ) :
    group L f r = (2*radius r+1)*f r (radius r) := by
  rw [group,levels]
  calc
    _ = ∑ q ∈ values (mag (α:= Site L)), f r (radius r) / joint L s r (radius r) *
        joint L s r q := sum_congr rfl fun q _ => hf.factor r q
    _ = _ := by rw [← Finset.mul_sum,joint_marginal,sphere_top,mul_left_comm,← hf.factor]

theorem high_total (L : ℕ) [NeZero L] (hs : 0 ≤ s) : total L (high L s) = B L s := by
  unfold total B
  refine sum_congr rfl fun r _ => ?_
  rw [(high_flat L s).sum,high]
  split
  · next h => rw [(k_zero hs h).1]
  rfl

end Dyson.Core.Polar
