module
public import Dyson.Core.Thinning.Law

@[expose] public section
noncomputable section
namespace Dyson.Core.Mass
open Finset Matrix Dyson.Core.Symmetric Window Thinning Boxes HalfPlane Quantum Filter Topology NormedSpace
open scoped Classical

set_option linter.unusedSectionVars false
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {L R C k n r : ℕ} [NeZero L] {s a b c d h t z ε η u δ l κ : ℝ} {p : Site L → ι}
variable {P : Finset α} {π τ : Perm α}

theorem orbit_size (f : Local P) (π : Perm α) {c : Cycle (plain (f.val*π))}
    (hc : c ∉ P.image (orbit (plain (f.val*π)))) (i : fiber (plain (f.val*π)) c) :
    length (plain π) (orbit (plain π) (point i)) ≤ length (plain (f.val*π)) c := by
  let A := plain (f.val*π)
  have he (x : α) (hx : orbit A x = c) : orbit A (π x) = c := by
    have hv : orbit A (f.val (π x)) = c := (orbit_perm A x).trans hx
    have hn : π x ∉ P := fun h => hc (mem_image.mpr
      ⟨f.val (π x),(belongs f _).mpr h,hv⟩)
    rwa [Dyson.Core.Symmetric.outside f hn] at hv
  have hi (n : ℕ) : orbit A ((π^n) (point i)) = c := by
    induction n with
    | zero => rw [pow_zero]; exact i.property
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact he _ ih
  let extend : fiber (plain π) (orbit (plain π) (point i)) → fiber A c :=
    fun j => ⟨j.val,by
      obtain ⟨n,hn⟩ := (orbit_eq.mp j.property.symm).exists_nat_pow_eq
      rw [← hn]
      exact hi n⟩
  exact Fintype.card_le_of_injective extend (fun i j h =>
    Subtype.ext (congrArg (fun x : fiber A c => x.val) h))

def flag (r : ℕ) (a : Lift α) (i : α) : ℝ :=
  if r ≤ length a (orbit a i) then 1 else 0

theorem flag_sum (r : ℕ) (a : Lift α) : ∑ i, flag r a i = longLength r a := by
  rw [← cycle_sum a,longLength]
  apply sum_congr rfl
  intro c _
  have he (i : fiber a c) : orbit a (point i) = c := i.property
  simp only [flag,he,sum_const,card_univ,nsmul_eq_mul,long,length]
  split <;> rename_i h <;> simp [h]

theorem loss (f : Local P) (π : Perm α) (r : ℕ) :
    longLength r (plain π) ≤ longLength r (plain (f.val*π)) + P.card*(r:ℝ) := by
  let A := plain (f.val*π)
  let U := P.image (orbit A)
  have hh (c : Cycle A) :
      ∑ i : fiber A c, flag r (plain π) (point i) ≤ long r (length A c) +
      (if c ∈ U then (r:ℝ) else 0) := by
    have hu : ∑ i : fiber A c, flag r (plain π) (point i) ≤ (length A c:ℝ) := by
      refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => ?_)).trans_eq ?_
      · unfold flag; split <;> norm_num
      · simp [length]
    by_cases hl : r ≤ length A c
    · rw [long,ite_eq_left hl]; split <;> linarith
    rw [long,ite_eq_right hl,zero_add]
    split
    · exact hu.trans (Nat.cast_le.mpr (le_of_not_ge hl))
    next hc =>
      exact sum_nonpos fun i _ => by
        rw [flag,ite_eq_right (fun he => hl (he.trans (orbit_size f π hc i)))]
  rw [← flag_sum,← cycle_sum A]
  refine (sum_le_sum (fun c _ => hh c)).trans ?_
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun c => c ∈ U) = U by ext; simp,
    sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
    (by positivity)) _

def tilt (r : ℕ) (l : ℝ) (π : Perm α) := Real.exp (-l * longMass r (plain π))

theorem tilt_bounds (hl : 0 ≤ l) (r : ℕ) (π : Perm α) :
    Real.exp (-l) ≤ tilt r l π ∧ tilt r l π ≤ 1 := by
  have hb := long_bounds r (plain π)
  have h1 : longMass r (plain π) ≤ 1 := div_le_one_of_le₀ hb.2 (by positivity)
  have h0 : 0 ≤ longMass r (plain π) := div_nonneg hb.1 (by positivity)
  rw [tilt,Real.exp_le_one_iff,Real.exp_le_exp]
  exact ⟨by nlinarith,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) h0⟩

theorem tilt_local {π : Perm (Site L)} {P : Finset (Site L)} (hl : 0 ≤ l)
    (hr : l * (C*r:ℝ) ≤ Real.log 2 * (L:ℝ)^3)
    (hp : P.card ≤ C) (f : Local P) : tilt r l (f.val * π) ≤ 2 * tilt r l π := by
  have he := (loss f π r).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hp) (Nat.cast_nonneg (α := ℝ) r)) _)
  unfold tilt longMass
  conv_rhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add,Real.exp_le_exp,volume,Nat.cast_pow,← mul_div_assoc,← mul_div_assoc,
    add_div_eq_mul_add_div _ _ (volume_pos L).ne',div_le_div_iff_of_pos_right (volume_pos L)]
  linarith [mul_le_mul_of_nonneg_left he hl]

end Dyson.Core.Mass
