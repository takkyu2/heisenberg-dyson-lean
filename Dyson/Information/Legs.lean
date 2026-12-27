module
public import Dyson.Information.Payment

@[expose] public section
noncomputable section
namespace Dyson.Information
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

variable {f : Family L} {a₀ : ℝ}

def payout (ν : Avg (Story L)) (f : Family L) := ν (fun r => ∑ i, f i r)
def tilt (t : ℝ) (f : Family L) (i : Site L) (r : Story L) := 1+t*f i r

theorem tilt_small (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (ha : |a₀| ≤ 1) :
    Small (1+t*a₀) := by
  have he : |t*a₀| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 ha).trans ht.2
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem log_tilt (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (ha : |a₀| ≤ 1) :
    t*a₀-4*t^2 ≤ log (1+t*a₀) := by
  have he := (tilt_small ht ha).price (hb:=show Small 1 from by constructor <;> norm_num)
  rw [log_one,div_one,add_sub_cancel_left] at he
  have hh := sq_le_sq.mpr (ha.trans (le_abs_self _))
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

theorem leg_le (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (htr : Tracks 1 f)
    (hf : ∀ i r, |f i r| ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    t*(payout (paintLaw μ n h) f - payout (μ.run n) f) ≤
      vol L*(4*t^2+2*load μ n hh) + n*unitCost μ := by
  have hs : ∀ i r, Small (tilt t f i r) := fun i r => tilt_small ht (hf i r)
  have hu : Tracks 1 (tilt t f) := fun i r => by simp only [tilt,htr i r]
  have he := charge μ n hh hu hs
  have hlo : t*payout (paintLaw μ n h) f - vol L*(4*t^2) ≤
      paintLaw μ n h (fun r => ∑ i, log (tilt t f i r)) := by
    have hl := (paintLaw μ n h).mono (fun r =>
      sum_le_sum (s:=univ) fun i _ => log_tilt ht (hf i r))
    simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
      Avg.sub,Avg.scale,Avg.const,tilt,payout,vol] using hl
  have hhi : (∑ i, log (μ.run n (tilt t f i))) ≤ t*payout (μ.run n) f := by
    rw [payout,Avg.sum,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    apply (log_le_sub_one_of_pos (Small.avg (ν:=μ.run n) (hs i)).pos).trans
    unfold tilt
    rw [Avg.add,Avg.const,Avg.scale,add_sub_cancel_left]
  linarith

theorem legs (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (htr : Tracks 1 f)
    (hf : ∀ i r, |f i r| ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    t*|payout (paintLaw μ n h) f / vol L - payout (μ.run n) f / vol L| ≤
      4*t^2 + 2*load μ n hh + n*(err L*μ.d^2) := by
  have hn : Tracks 1 (fun i r => -f i r) := fun i r => congrArg Neg.neg (htr i r)
  have h₁ := leg_le μ n hh htr hf ht
  have h₂ := leg_le μ n hh hn (by simpa using hf) ht
  simp only [payout,sum_neg_distrib,Avg.neg,unitCost] at h₁ h₂
  rw [← sub_div,abs_div,abs_of_pos (vol_pos L),← mul_div_assoc,div_le_iff₀ (vol_pos L),
    ← abs_of_nonneg ht.1,← abs_mul]
  simp only [abs_of_nonneg ht.1] at *
  unfold payout
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Dyson.Information
