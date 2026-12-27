module
public import Dyson.Core.Sweeps.Distance
public import Dyson.Core.Sweeps.Combine

/-! Entrywise comparison per Bernoulli gate. The off-diagonal
cost is local; unchanged sites have exactly unit weight. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.Sweeps
open Finset Matrix Network Exposure HalfPlane Pass Ports Dyson.Core.Geometry
open scoped Classical
attribute [local irreducible] Dyson.Core.Geometry.ball

variable {L : ℕ} [NeZero L] {p q : ℝ}

def hop (e : Edge L) : M (Site L) := Matrix.of fun i j =>
  (if i = e.1 ∧ j = tip e then 1 else 0) + (if i = tip e ∧ j = e.1 then 1 else 0)

def band (e : Edge L) (q : ℝ) := (1 : M (Site L)) + q • hop e

def premium (e : Edge L) (p : ℝ) (r : Bool) := band e (2*(p+fired r))

omit [NeZero L] in
theorem hop_pos (e : Edge L) (i j) : 0 ≤ hop e i j := by
  simp only [hop,Matrix.of_apply]; split_ifs <;> norm_num

theorem band_major (e : Edge L) (hq : 0 ≤ q) : Below 1 (band e q) := by
  intro i j
  exact ⟨Submarkov.one.nonneg _ _,le_add_of_nonneg_right (mul_nonneg hq (hop_pos _ _ _))⟩

omit [NeZero L] in
theorem band_self (e : Edge L) : (band e q)ᵀ = band e q := by
  have he : (hop e)ᵀ = hop e := by ext; simp [hop,and_comm,add_comm]
  simp [band,he]

theorem hop_swap (e : Edge L) (i : Site L) (h : Equiv.swap e.1 (tip e) i ≠ i) :
    1 ≤ hop e i (Equiv.swap e.1 (tip e) i) ∧ steps i (Equiv.swap e.1 (tip e) i) ≤ 1 := by
  by_cases hx : i = e.1
  · subst i
    rw [Equiv.swap_apply_left]
    exact ⟨(by simp [hop]; split_ifs <;> norm_num),steps_tip _⟩
  by_cases hy : i = tip e
  · subst i
    rw [Equiv.swap_apply_right,steps_symm]
    exact ⟨(by simp [hop]; split_ifs <;> norm_num),steps_tip _⟩
  exact (h (Equiv.swap_apply_of_ne_of_ne hx hy)).elim

omit [NeZero L] in
theorem off_diag (e : Edge L) (B : Finset (Site L)) (r : Bool) (hp : 0 ≤ p)
    (i j : Site L) (h : i ≠ j) :
    pick p e.1 (tip e) B r i j ≤
      if Equiv.swap e.1 (tip e) i = j then p + fired r else 0 := by
  by_cases he : Equiv.swap e.1 (tip e) i = j <;>
    by_cases hd : Disjoint B {e.1,tip e} <;> cases r <;>
      simp [pick,mixSwap,blend,route,fired,h,he,hd,hp]

theorem amplify_pick (e : Edge L) (B : Finset (Site L)) (r : Bool)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Amplify (pick p e.1 (tip e) B r) (premium e p r) := by
  have hk := ((pick_env hp e.1 (tip e)).flow B r).forward
  have hq : 0 ≤ 2*(p+(fired r:ℝ)) := mul_nonneg (by norm_num)
    (add_nonneg hp.1 (Nat.cast_nonneg _))
  have hb := band_major e hq
  refine ⟨hk.nonneg,hb,fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    rw [steps_self,pow_zero,one_mul]
    exact (hk.le_one _ _).trans ((Matrix.one_apply_eq i).ge.trans (hb i i).2)
  have hd := off_diag e B r hp.1 i j h
  split at hd
  · next he =>
    subst j
    obtain ⟨ha,hs⟩ := hop_swap e i (Ne.symm h)
    have ht : (2:ℝ)^steps i (Equiv.swap e.1 (tip e) i) ≤ 2 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans_eq (pow_one _)
    simp only [premium,band,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply_ne h,zero_add]
    exact (mul_le_mul ht hd (hk.nonneg _ _) (by norm_num)).trans (le_mul_of_one_le_right hq ha)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (hb.top _ _)

theorem premium_limit (e : Edge L) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    MLimit (Trial.swap e.1 (tip e) hp) (premium e p) (band e (10*p)) := by
  intro i j
  have he := (((limitAt.const (Trial.swap e.1 (tip e) hp) p).add
    (fired_bound _ _ hp)).scale (by norm_num : (0:ℝ) ≤ 2)).scale (hop_pos e i j)
  have hf := (limitAt.const _ ((1 : M (Site L)) i j)).add he
  rw [show 2*(p+4*p) = 10*p by ring] at hf
  simpa only [premium,band,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_comm (hop e i j)] using hf

end Dyson.Core.Sweeps
