module
public import Dyson.Core.Bridge.Coarse

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}
variable {a₀ : Trial (Site L) Ω} {t w : Ω → Strip L} {ρ : ℝ}
variable {τ A : ℝ}
open Dilute Filter Topology
variable {m U R : ℕ}


def limitTest (m : ℕ) := 6^128 + (testsAt m)^4

structure Spacious (L m : ℕ) [NeZero L] : Prop where
  big : Large L m
  room : 100*blockSize m < L
  field : 64^4 * (limitTest m:ℝ) ≤ smallRate m ^ 4 * L

theorem Sufficient.large (h : Sufficient m) :
    ∀ᶠ L : ℕ in atTop, ∀ _ : NeZero L, Spacious L m := by
  have hp := pow_pos (smallRate_pos m) 4
  filter_upwards [h.1.large,eventually_gt_atTop (100*blockSize m),
    tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
      (eventually_ge_atTop (64^4*(limitTest m:ℝ) / smallRate m^4))] with L hl hw ht _
  exact ⟨hl _,hw,by rw [mul_comm _ (L:ℝ)]; exact (div_le_iff₀ hp).mp ht⟩

def Bright (L : ℕ) (z : ℝ) := z ∈ Set.Ico (0:ℝ) 1 ∧ 1 ≤ (1-z)^2*(L:ℝ)^5

theorem Spacious.gap_bound (h : Spacious L m) (hb : Bright L z)
    (hk : k^4 ≤ limitTest m * L) : gap L (smallRate m)*k ≤ 1-z := by
  rw [gap,volume,Nat.cast_pow,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (smallRate_pos m) (volume_pos L))]
  have ha := smallRate_pos m
  have hz := sub_nonneg.mpr hb.1.2.le
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    (64*(k:ℝ))^4 ≤ 64^4*((limitTest m:ℝ)*L) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)
    _ ≤ smallRate m^4 * L * L := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.field (by positivity)
    _ ≤ smallRate m^4 * L * L * ((1-z)^2*(L:ℝ)^5)^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.2)
    _ = _ := by ring

theorem Spacious.edge (h : Spacious L m) (hb : Bright L z) :
    z ∈ Set.Icc (0:ℝ) (edgeOf L m) := by
  refine ⟨hb.1.1,?_⟩
  rw [edgeOf,endPoint,le_sub_comm]
  exact h.gap_bound hb ((Nat.le_add_left _ _).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos L)))

theorem Spacious.probe (h : Spacious L m) (hb : Bright L z)
    (hk : k^128 ≤ 6^128 * L) : gap L (smallRate m)*k ≤ 1-z := by
  apply h.gap_bound hb
  rcases k.eq_zero_or_pos with he|he
  · simp [he]
  exact (Nat.pow_le_pow_right he (by decide : 4 ≤ 128)).trans
    (hk.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

theorem marks_rare (h : Program p a₀ t) (he : ∀ r, edges (t r) = rounds L n)
    (hn : 0 < n) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ht : size L*(4*p) ≤ τ) :
    prob a₀ z (fun i _ => tooMany n (t i)) ≤ τ := by
  have he' := (h.marks he).assess_le hz ∅
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),prob,← assess_scale]
  refine le_trans ?_ (he'.trans ?_)
  · refine assess_mono _ _ hz fun i B _ => ?_
    split
    next hm => rw [mul_one]; exact_mod_cast (Nat.le_of_lt hm)
    rw [mul_zero]; exact Nat.cast_nonneg _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Dyson.Core.Bridge
