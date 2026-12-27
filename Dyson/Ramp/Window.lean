module
public import Dyson.Ramp.Tower

@[expose] public section
noncomputable section
namespace Dyson.Ramp
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Rotation (Slow)
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

def levelAt (s : ℝ) := Nat.log 2 (height s+1)+1
def window (s : ℝ) := 2*lengthAt s (levelAt s)+1+4*width s

theorem level_eq (s : ℝ) : height s ≤ 2^levelAt s ∧ 2^levelAt s ≤ 2*(height s+1) := by
  obtain ⟨h1,h2⟩ := Shelter.lower_dyadic (height s+1)
  rw [levelAt,pow_succ'];omega

theorem level_rate (s : ℝ) : safeRate (levelAt s) ≤ dust s := by
  have he : gauge s ≤ ((2:ℕ)^levelAt s:ℕ) :=
    (Nat.le_ceil (gauge s)).trans (Nat.cast_le.mpr (level_eq s).1)
  rw [safeRate,dust,← log_le_log_iff (by positivity) (exp_pos _),log_pow,
    log_div (by norm_num) (by norm_num),log_one,log_exp]
  linarith only [he,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/4 ≤ log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) ((2:ℕ)^levelAt s))]

theorem level_size : Size 0 (fun s => (((2:ℕ)^levelAt s:ℕ):ℝ)) := by
  apply ((Size.const (2:ℝ)).prod (height_size.sum (Size.const 1))).mono
  filter_upwards with s;rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (level_eq s).2

theorem wing_size : Size 1 (fun s => (lengthAt s (levelAt s):ℝ)) := by
  have he := (Size.const 20).mul (width_size.mul (level_size.power 128))
  apply (he.weaken (by norm_num : (0:ℝ)+(1+0) ≤ 1)).congr
  filter_upwards with s
  simp only [lengthAt,rangeAt,unitAt,Geometry.stride,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,← pow_mul,mul_comm (levelAt s) 128]

theorem window_size : Size 1 (fun s => (window s:ℝ)) := by
  simp only [window,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact ((((Size.const _).mul wing_size).weaken (by norm_num)).sum
    ((Size.const _).weaken (by norm_num))).sum (((Size.const _).mul width_size).weaken
      (by norm_num))

theorem vol_size {f : ℝ → ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hf : Size b (fun s => (f s:ℝ))) : Size (3*b) (fun s => Geometry.vol (f s)) :=
  ((((Size.const 2).mul hf).weaken (by linarith : 0+b ≤ b)).sum
    ((Size.const 1).weaken hb)).pow 3 |>.weaken (by norm_num)

def exposed (C s : ℝ) := 2*dust s + Geometry.vol (window s) * (risk C s + dust s)

theorem exposed_fast (hc : 0 < C) : Fast (exposed C) :=
  (dust_fast.const 2).sum ((vol_size (by norm_num) window_size).mul_fast
    ((risk_fast hc).sum dust_fast))

end Dyson.Ramp
