module
public import Dyson.Contact.Variance
public import Dyson.Core.Dyadic.Moment

@[expose] public section
noncomputable section
namespace Dyson.Contact
open Finset Filter Topology Real Matrix Dyson.Core
open Dyson.Core.Pointed (Avg)
open Dyson.Core.Quantum
open Dyson.Core.FreeEnergy Dyson.Core.Diamagnetic Dyson.Core.Curvature
open Dyson.Core.HalfPlane (down avoidProb)
open Dyson.Core.BoxFlux (targetZ)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Ledger (one one_le one_nn)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {V : Edge L → ℝ} {σ τ : Spin (Site L)} {hh : 0 ≤ h}

open Dyson.Core.Dyadic (scale)
open Dyson.Core.Shelter (boxAvg)

variable [NeZero N]

def test (s : ℝ) (N : ℕ) [NeZero N] (x : Site L) (a : Edge L) :=
  Dyadic.test 0 x N a / √s

def stream (a : Play L) := Shelter.axisFlux a.2 (tape a.1)

def block (N : ℕ) [NeZero N] (x : Site L) (a : Play L) :=
  scale N * boxAvg N (stream a) x

theorem affordable (hs : 1 ≤ s) (N : ℕ) [NeZero N] (x : Site L) :
    budget s (test s N x) ≤ 1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have hm : |beam N/√s| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (beam_pos _),abs_of_nonneg (sqrt_nonneg _)]
    apply (div_le_self (beam_pos _).le (one_le_sqrt.mpr hs)).trans
    unfold beam
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [Real.one_le_sqrt.mpr (one_le_pow₀ hn (n:=3))])
  have he (e : Edge L) :
      cosh (2*test s N x e)-1 =
      if e ∈ Dyadic.group 0 x N then cosh (2*(beam N/√s))-1 else 0 := by
    by_cases h : e ∈ Dyadic.group 0 x N <;> simp [test,Dyadic.test,h]
  have hh : (Dyadic.group 0 x N).card ≤ N^3 :=
    card_image_le.trans_eq (card_univ.trans (volume N))
  have ht : 0 < s := zero_lt_one.trans_le hs
  simp only [budget,he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  apply le_trans (b:=s*((N:ℝ)^3*(4*(beam N/√s)^2)))
  · apply mul_le_mul_of_nonneg_left _ ht.le
    apply (mul_le_mul_of_nonneg_left (cosh_small hm) (Nat.cast_nonneg _)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  rw [div_pow,sq_sqrt ht.le,← mul_div_assoc,← mul_div_assoc,beam_sq,
    mul_div_cancel₀ _ ht.ne']

theorem scale_pos (N : ℕ) [NeZero N] : 0 < scale N := by
  have := NeZero.pos N
  unfold scale;positivity

theorem box_current (hs : 1 ≤ s) (hn : N ≤ L) (x : Site L) (a : Play L) :
    block N x a = (2*√s)*current (test s N x) a := by
  have he : current (test s N x) a =
      Shelter.integral (Dyadic.test 0 x N) a.2 (tape a.1) / √s := by
    rw [current,Shelter.line,Shelter.line,Finset.sum_div];apply sum_congr rfl
    intro e _;rw [test,div_mul_eq_mul_div]
  have ht := zero_lt_one.trans_le hs
  have hv := scale_pos N
  have hi : (N:ℝ)^3 = scale N ^ 2 := (sq_sqrt (by positivity)).symm
  rw [he,Dyadic.average hn,block,hi,beam]
  change scale N * boxAvg N (Dyadic.read 0 (tape a.1) a.2) x =
    _ * (1/(2*scale N)*(scale N^2*_) / √s)
  field_simp

end Dyson.Contact
