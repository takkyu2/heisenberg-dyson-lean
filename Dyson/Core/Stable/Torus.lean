module
public import Dyson.Core.Stable.PinField

/-! Physical identification of the unconditioned pinned law on the
same torus as the quantum pressure. No limit of fields is taken here. -/

@[expose] public section
noncomputable section
namespace Dyson.Core.HalfPlane
open Finset Filter Topology

variable {L : ℕ} [NeZero L] {s : ℝ}

def priorPerm (L : ℕ) [NeZero L] (s : ℝ) : Equiv.Perm (Site L) → ℝ :=
  evolve Prod.fst tip s 1

def pinZ (L : ℕ) [NeZero L] (s h : ℝ) (P : Finset (Site L)) :=
  softTotal (Real.exp (-h)) (priorPerm L s) P

def avoidProb (L : ℕ) [NeZero L] (s h : ℝ) (i : Site L) :=
  softProb (Real.exp (-h)) (priorPerm L s) ∅ (fun m => Blocked m.2 (∅ ∪ m.1) i)

def avoidDensity (L : ℕ) [NeZero L] (s h : ℝ) :=
  (∑ i, avoidProb L s h i) / (L:ℝ)^3

theorem priorPerm_spin (hs : 0 ≤ s) (σ : Spin (Site L)) :
    (∑ π, if paint (plain π) σ = σ then priorPerm L s π else 0) = spinMass s σ := by
  have he := torus_distribution hs
    (fun π => if paint (plain π) σ = σ then (1:ℝ) else 0)
  have hf (ω : History (Edge L)) :
      paint (plain (run bond ω).perm) σ = paint (run bond ω) σ := rfl
  simp only [hf,mul_ite,mul_one,mul_zero] at he
  exact he.unique (spinMass_hasSum hs σ)

theorem pinZ_formula (hs : 0 ≤ s) (h : ℝ) (P : Finset (Site L)) :
    pinZ L s h P = Real.exp (-h*(L:ℝ)^3/2) *
      ∑ σ : Spin (Site L), if Disjoint P (down σ) then spinMass s σ * Real.exp (h * mag σ) else 0 := by
  rw [pinZ,soft_spin, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [priorPerm_spin hs]
  split
  · rw [mul_left_comm,← Real.exp_add,← Real.exp_nat_mul, mag_down,volume,Nat.cast_pow]
    congr 2
    ring
  · rw [mul_zero]

theorem pinZ_field (hs : 0 ≤ s) (h : ℝ) :
    pinZ L s h ∅ = Real.exp (-h*(L:ℝ)^3/2) * fieldZ L s h := by
  simp [pinZ_formula hs,fieldZ_spin hs h]

theorem pinZ_ratio (hs : 0 ≤ s) (h : ℝ) (P : Finset (Site L)) :
    pinZ L s h P / pinZ L s h ∅ =
      ∑ σ : Spin (Site L), if Disjoint P (down σ) then spinLaw s h σ else 0 := by
  rw [pinZ_formula hs, pinZ_field hs, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  simp [Finset.sum_div,ite_div,spinLaw]

theorem avoidProb_spin (hs : 0 ≤ s) (h : ℝ) (i : Site L) :
    avoidProb L s h i =
      2 * (∑ σ : Spin (Site L), if i ∈ down σ then spinLaw s h σ else 0) := by
  rw [avoidProb,softProb,blocked_difference]
  change 2*(pinZ L s h ∅ - pinZ L s h {i}) / pinZ L s h ∅ = _
  have hn : pinZ L s h ∅ ≠ 0 := by
    rw [pinZ_field hs]; exact (mul_pos (Real.exp_pos _) (fieldZ_positive hs h)).ne'
  rw [mul_div_assoc,sub_div, div_self hn,pinZ_ratio hs,← spinLaw_total (L := L) hs h,
    ← Finset.sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun σ _ => by by_cases hi : i ∈ down σ <;> simp [hi]

theorem avoidDensity_eq (hs : 0 ≤ s) (h : ℝ) :
    avoidDensity L s h = 1 - 2*mL L s h := by
  have he : (∑ i, avoidProb L s h i) = (L:ℝ)^3 - 2*magMean L s h := by
    simp only [avoidProb_spin hs, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hf (σ : Spin (Site L)) :
        2 * (∑ i, if i ∈ down σ then spinLaw s h σ else 0) =
          spinLaw s h σ * (L:ℝ)^3 - 2*(spinLaw s h σ * mag σ) := by
      rw [← Finset.sum_filter,show univ.filter (fun i => i ∈ down σ) = down σ by ext; simp,
        sum_const,nsmul_eq_mul,mag_down,volume,Nat.cast_pow]
      ring
    rw [Finset.mul_sum]
    simp only [hf,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,spinLaw_total hs h,
      one_mul,magMean]
  rw [avoidDensity,he,mL,sub_div,div_self (volume_pos L).ne', mul_div_assoc]

theorem limit_density (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, |avoidDensity (side n) s h - (1-2*m s)| < ε := by
  filter_upwards [ordered_magnetization hs (half_pos hε)] with h hh
  filter_upwards [hh] with n hn
  rw [avoidDensity_eq hs,abs_lt]
  rw [abs_lt] at hn
  constructor <;> linarith

theorem torus_sparse (hs : 0 ≤ s) {h : ℝ} (hh : 0 ≤ h) (P T : Finset (Site L)) :
    softProb (Real.exp (-h)) (priorPerm L s) P (AllBlocked P T) ≤
      (2 * softFraction (Real.exp (-h)) (priorPerm L s) (P ∪ T) T) ^ T.card :=
  (valid_clock Prod.fst tip hs).soft_return
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩ P T

end Dyson.Core.HalfPlane
