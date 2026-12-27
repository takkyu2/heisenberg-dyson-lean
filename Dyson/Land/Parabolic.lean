module
public import Dyson.Land.Space
public import Dyson.Land.Lazy

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

def unitTime := 128*stiffnessCost+1
def base := 16*massCoeff+1
def lengthAt (v : ℝ) := √(1+v/unitTime)

theorem unit_ge : 1 ≤ unitTime := by unfold unitTime;linarith only [stiffnessCost_pos]
theorem unit_pos : 0 < unitTime := zero_lt_one.trans_le unit_ge
theorem base_ge : 1 ≤ base := by unfold base;linarith only [Pass.mass_pos]
theorem base_pos : 0 < base := zero_lt_one.trans_le base_ge

theorem lengthAt_ge (ht : 0 ≤ t) : 1 ≤ lengthAt t := by
  have := unit_pos
  simpa only [lengthAt,Real.sqrt_one] using sqrt_le_sqrt (le_add_of_nonneg_right
    (a:=(1:ℝ)) (div_nonneg ht this.le))

theorem lengthAt_bound (ht : 0 ≤ t) : lengthAt t ≤ 1+t := by
  have hh := lengthAt_ge ht
  have he : lengthAt t ^2 = 1+t/unitTime := sq_sqrt (by have := unit_pos;positivity)
  nlinarith only [hh,he,div_le_self ht unit_ge]

theorem lengthAt_sq (ht : 0 ≤ t) : lengthAt t ^2 = 1+t/unitTime :=
  sq_sqrt (by have := unit_pos;positivity)

theorem growth (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1) :
    lengthAt (t+d)^3 ≤ 8*lengthAt t^3 ∧
    (lengthAt (t+d)^3-lengthAt t^3)*unitTime ≤ 4*d*lengthAt t := by
  let a := lengthAt t
  let b := lengthAt (t+d)
  have ha : 1 ≤ a := lengthAt_ge ht
  have hb : 1 ≤ b := lengthAt_ge (by linarith)
  have hp : b^2 = a^2 + d / unitTime := by
    rw [show b=lengthAt (t+d) from rfl,show a=lengthAt t from rfl,
      lengthAt_sq (by linarith),lengthAt_sq ht,add_div];ring
  have hs : b ≤ 2*a := by nlinarith only [hp,ha,hb,(div_le_self hd.le unit_ge).trans hd']
  refine ⟨(pow_le_pow_left₀ (by linarith : 0 ≤ b) hs 3).trans_eq (by ring),?_⟩
  have hm : a ≤ b := sqrt_le_sqrt (by
    gcongr; exact unit_pos.le;linarith)
  have he : b^3 - a^3 ≤ (b^2-a^2)*(b+a) := by
    nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ b))
      (sub_nonneg.mpr hm)]
  refine (mul_le_mul_of_nonneg_right he unit_pos.le).trans ?_
  rw [hp,add_sub_cancel_left,mul_right_comm,div_mul_cancel₀ _ unit_pos.ne']
  nlinarith only [hd,hs,ha]

theorem step_bound {A D : ℝ} (ht : 0 ≤ t) (hd : 0 < d) (hd' : d ≤ 1)
    (ha : A*lengthAt t^3 ≤ base) (hC : 0 ≤ C) (hca : C ≤ A)
    (hN : A ≤ massCoeff/(lengthAt t)^3 + 4*stiffnessCost*lengthAt t^2*D)
    (hD : d*D ≤ 3*(A-C)) :
    C * lengthAt (t+d)^3 ≤ base := by
  have hy := growth ht hd hd'
  have hr : 0 < lengthAt t := zero_lt_one.trans_le (lengthAt_ge ht)
  by_cases hs : C ≤ 2*(massCoeff/lengthAt t^3)
  · apply (mul_le_mul_of_nonneg_left hy.1 hC).trans
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8*lengthAt t^3)).trans
    rw [mul_mul_mul_comm,div_mul_cancel₀ _ (by positivity)]
    unfold base;linarith only
  have hn : C ≤ 8*stiffnessCost*lengthAt t^2*D := by linarith only [hN,hca,hs]
  have hw := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ 8*stiffnessCost*lengthAt t^2 by have := stiffnessCost_pos;positivity)
  have hx : C*d ≤ 24*stiffnessCost*lengthAt t^2*(A-C) := by
    linarith only [hw,mul_le_mul_of_nonneg_right hn hd.le]
  have hz := mul_le_mul_of_nonneg_right hx hr.le
  have hq : C*(lengthAt (t+d)^3-lengthAt t^3) ≤ (A-C)*lengthAt t^3 := by
    apply le_of_mul_le_mul_right _ unit_pos
    have hu : 96*stiffnessCost ≤ unitTime := by unfold unitTime;linarith only [stiffnessCost_pos]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hca) (pow_nonneg hr.le 3)),
      mul_le_mul_of_nonneg_left hy.2 hC,hz]
  linarith only [ha,hq]

theorem step_decay (hs : Rotation.Slow μ) (hB : Clear B) (hc : seen B c = none)
    (ht : 0 ≤ t) (hl : 12*(t+22) < L) (hf : Packet B f) (hk : norm2 f * lengthAt t^3 ≤ base) :
    norm2 (gate μ B c *ᵥ f) * lengthAt (t+μ.d)^3 ≤ base := by
  have hd := dissipation (c:=c) hs hc f
  have he := dirichlet_pos B f
  have hh : norm2 (gate μ B c *ᵥ f) ≤ norm2 f := by
    linarith only [hd,mul_nonneg μ.nn he]
  apply step_bound ht μ.hd μ.dt hk (Pass.norm2_pos _) hh _ hd
  let k := ⌈lengthAt t⌉₊
  have hu := lengthAt_ge ht
  have ha : 0 < lengthAt t := zero_lt_one.trans_le hu
  have h1 : lengthAt t ≤ k := Nat.le_ceil _
  have h2 : (k:ℝ) < lengthAt t + 1 := Nat.ceil_lt_add_one ha.le
  have kp : 0 < k := by exact_mod_cast ha.trans_le h1
  have hb : 12*(k+20) < L := by
    have hp : 12*((k:ℝ)+20) < L := by linarith only [hl,h2,lengthAt_bound ht]
    exact_mod_cast hp
  apply (hB.nash hf kp hb).trans
  refine add_le_add (div_le_div_of_nonneg_left Pass.mass_pos.le (by positivity)
    (pow_le_pow_left₀ ha.le h1 3)) (mul_le_mul_of_nonneg_right ?_ he)
  rw [mul_right_comm 4 stiffnessCost,mul_comm _ stiffnessCost]
  have ht' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) (show (k:ℝ) ≤ 2*lengthAt t by linarith) 2
  rw [mul_pow] at ht'
  exact mul_le_mul_of_nonneg_left (by linarith only [ht']) stiffnessCost_pos.le

end Dyson.Land
