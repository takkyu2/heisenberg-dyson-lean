module
public import Dyson.Growth.Fast

@[expose] public section
noncomputable section
namespace Dyson.Growth
open Finset Filter Topology Real
open scoped Classical

variable {f g : ℝ → ℝ} {a b c : ℝ} {n : ℕ}

theorem Size.prod (h : Size 0 f) (k : Size 0 g) : Size 0 (fun s => f s*g s) :=
  (h.mul k).weaken (by norm_num)

theorem Size.power (h : Size 0 f) (n : ℕ) : Size 0 (fun s => f s^n) :=
  (h.pow n).weaken (by simp)

theorem Size.base (h : Size 0 f) : Size 0 (fun s => Land.price (f s)) :=
  (Size.const _).prod (((Size.const _).prod ((Size.const _).sum h)).power _)

theorem Size.allowance (h : Size 0 f) : Size 0 (fun s => Channel.allowance (f s)) :=
  (Size.const _).sum (((Size.const _).prod h.base).prod h)

theorem Size.distance (h : Size 0 f) : Size 0 (fun s => Channel.distance (f s)) :=
  ((Size.const _).prod h.base).prod h

theorem Size.precision (h : Size 0 f) : Size 0 (fun s => Channel.precision (f s)) :=
  ((Size.const _).prod h.base).prod h.distance

theorem Size.amount (h : Size 0 f) : Size 0 (fun s => Grain.amount (f s) (height s)) := by
  unfold Grain.amount Grain.constant
  exact ((((Size.const _).sum ((Size.const _).prod height_size)).prod (Size.const _)).prod
    ((((Size.const _).sum h).prod h).prod ((Size.const _).prod h.base))).sum
    (((Size.const _).prod h.base).prod h)

theorem Size.fare (h : Size 0 f) : Size 0 (fun s => Drag.fare (f s) (height s)) := by
  unfold Drag.fare Drag.shift Grain.constant
  exact (((Size.const _).prod (((Size.const _).prod h.precision).sum
    ((Size.const _).prod h.base))).prod h).sum (((Size.const _).prod h.amount).prod h)

theorem Size.toll (h : Size 0 f) : Size 0 (fun s => Distant.toll (f s) (gauge s) (height s)) := by
  unfold Distant.toll Distant.width
  exact ((Size.const _).prod h.fare).prod (((Size.const _).prod
    (((Size.const _).sum h).sum (gauge_size.prod (((Size.const _).prod h.allowance).sum
      (Size.const _))))).power _)

def quota (s : ℝ) := (gauge s)^7
def factor (s : ℝ) := 10*(quota s)^3
def dust (s : ℝ) := exp (0-1/4*gauge s)
def radius (s : ℝ) := ⌈4*gauge s*√(1+s)⌉₊
def city (s : ℝ) := ⌈s^3⌉₊

theorem dust_pos (s : ℝ) : 0 < dust s := exp_pos _
theorem dust_le (s : ℝ) : dust s ≤ 1 := exp_le_one_iff.mpr (by linarith [gauge_nn s])
theorem quota_nn (s : ℝ) : 0 ≤ quota s := pow_nonneg (gauge_nn _) _
theorem factor_nn (s : ℝ) : 0 ≤ factor s := by have := quota_nn s;unfold factor;positivity

theorem quota_size : Size 0 quota := gauge_size.power _
theorem factor_size : Size 0 factor := (Size.const _).prod (quota_size.power _)
theorem dust_fast : Fast dust := quick (by norm_num) _
theorem radius_size : Size (1/2) (fun s => (radius s:ℝ)) :=
  (((Size.const _).prod gauge_size).mul (((Size.const _).weaken (by norm_num : (0:ℝ) ≤ 1)).sum
    Size.id).root).weaken (by norm_num) |>.ceil (by norm_num)

theorem city_size : Size 3 (fun s => (city s:ℝ)) :=
  ((Size.id.pow 3).weaken (by norm_num)).ceil (by norm_num)

def tiny (s : ℝ) := Distant.expense (s^2) (dust s) (Distant.loss (dust s) (gauge s))

theorem small : Fast tiny := by
  have he := (dust_fast.mul (((Size.const 8).mul ((Size.id.pow 2).pow 2)).add
    (Size.const 32))).sum (((quick (show (0:ℝ) < 3/4 by norm_num) 12).const 12).sum
      (dust_fast.const 6))
  apply he.congr
  filter_upwards with s
  unfold tiny Distant.expense Distant.loss dust
  rw [show exp (12-gauge s) = exp (12-3/4*gauge s)*exp (0-1/4*gauge s) by
    rw [← exp_add];congr 1;ring]
  field_simp

end Dyson.Growth
