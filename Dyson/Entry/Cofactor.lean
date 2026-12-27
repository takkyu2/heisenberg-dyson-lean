module
public import Dyson.Entry.Halves

@[expose] public section
noncomputable section
namespace Dyson.Entry
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}

theorem minor_visit (hu : Submarkov U) (hz : z ∈ Set.Ico (0:ℝ) 1) (x : Site L) :
    minor z 0 U * visit z U x = minor z (Pin.bump x x) U - 2*minor z 0 U := by
  rw [minor,add_zero,visit,mul_sub,Pin.bump_det _
      (hu.det (by rw [abs_of_nonneg hz.1];exact hz.2)),minor,
    add_sub_right_comm (1 : M (Site L))];ring

theorem zero_within (L : ℕ) [NeZero L] : Within 1 (0 : M (Site L)) := by
  intro i j;simp

theorem bump_within (x : Site L) : Within 1 (Pin.bump x x) := by
  intro i j
  simp only [Pin.bump,vecMulVec_apply];split_ifs <;> norm_num

def room (L : ℕ) [NeZero L] (z : ℝ) := cap L z*(1/(1-z)+1)

theorem cap_le (L : ℕ) [NeZero L] (hz : z ∈ Set.Ico (0:ℝ) 1) :
    cap L z ≤ room L z := by
  have hp : 0 ≤ cap L z := sum_nonneg fun _ _ => abs_nonneg _
  exact le_mul_of_one_le_right hp (le_add_of_nonneg_left (div_nonneg zero_le_one
    (sub_nonneg.mpr hz.2.le)))

theorem move_charge (hz : z ∈ Set.Ico (0:ℝ) 1) (hm : Moves μ n (room L z) K)
    (hf : Reads x F) (B : Finset (Site L)) :
    |pairMean μ n (fun r w => Screen.ticket z B (r++w) * (visit z (actual B r w) x * F r)) -
      pairMean μ n (fun r w => Screen.ticket z B (r++w) * (toll μ B x z r w * F r))| ≤
        8*K*μ.d := by
  let f := fun r w => fee z B r w * F r
  have hc : Known B x (room L z) f := (hf.known _ B).grow (cap_le _ hz)
  have hd : Known B x (room L z) (fun r w => f r w * toll μ B x z r w) :=
    (hf.known z B).mul (toll_known hz μ B x)
  have hp := hm.both hz (bump_within x) hc
  have hq := hm.both hz (zero_within L) hc
  have ht := hm.both hz (zero_within L) hd
  have he (r w : Story L) :
      Screen.ticket z B (r++w) = fee z B r w * minor z 0 (actual B r w) := by
    rw [minor,add_zero];exact (raw_part ..).symm
  have ha (r w : Story L) :
      Screen.ticket z B (r++w) * (visit z (actual B r w) x * F r) =
        f r w * minor z (Pin.bump x x) (actual B r w) -
          2*(f r w * minor z 0 (actual B r w)) := by
    have hh : Submarkov (actual B r w) := raw_sub ..
    rw [he]
    unfold f
    linear_combination fee z B r w * F r * minor_visit hh hz x
  have hb (r w : Story L) :
      Screen.ticket z B (r++w) * (toll μ B x z r w * F r) =
        f r w * toll μ B x z r w * minor z 0 (actual B r w) := by
    rw [he];unfold f;ring
  have hj (r w : Story L) :
      f r w * toll μ B x z r w * minor z 0 (roundTrip μ B x r w) =
        f r w * minor z (Pin.bump x x) (roundTrip μ B x r w) -
          2*(f r w * minor z 0 (roundTrip μ B x r w)) := by
    unfold toll
    linear_combination f r w * minor_visit (round_sub μ B x r w) hz x
  simp only [ha,hb,hj,pairMean,Avg.sub,Avg.scale] at hp hq ht ⊢
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,
    (abs_le.mp hq).1,(abs_le.mp hq).2,(abs_le.mp ht).1,(abs_le.mp ht).2]

end Dyson.Entry
