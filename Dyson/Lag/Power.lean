module
public import Dyson.Lag.Scale

@[expose] public section
noncomputable section
namespace Dyson.Lag
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Pool
open Dyson.Core.Ledger (one_le one_nn)
open Dyson.Drag (wind)
open Dyson.Flood (course backwards)
open Dyson.Link (row dir Valid Sample)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v : Site L → ℝ} {z : ℝ} {α : Type}
variable {F G H : Pool.Field L}

theorem power (μ : Mesh L) (a : Play L) :
    ∑ x, advance μ a x^4 ≤ ∑ x, Speed.bound μ a.1 x^4 := by
  let f := drift μ a
  have ht (x : Site L) :
      advance μ a x^4 ≤ (course μ a.2 a.1 *ᵥ (fun y => f y^4)) x := by
    let ν := μ.run a.1.length
    let g := fun w => f (dest (Screen.update a.2 a.1 w) x)
    have hh := (pow_le_pow_left₀ (sq_nonneg _) (ν.square g) 2).trans (ν.square (fun w => g w^2))
    simp only [← pow_mul,Nat.reduceMul] at hh
    rw [advance,U,mulVec,dotProduct,Channel.course_eval,mulVec,dotProduct,Channel.course_eval]
    exact hh
  apply (sum_le_sum (fun x _ => ht x)).trans
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  simp only [← Finset.sum_mul,Channel.column_sum,one_mul]
  apply sum_le_sum;intro x _
  apply (le_of_eq (show f x ^ 4 = |f x|^4 by rw [Even.pow_abs (by norm_num : Even 4)])).trans
  exact pow_le_pow_left₀ (abs_nonneg _) (Speed.wind_bound ..) _

def big (s : ℝ) := (972*s)^4 + (2*4:ℝ)^4

theorem fourth (hs : Sample g hh C) :
    roots g hh (fun u => advance g.p u.1 u.2 ^ 4) ≤ big s := by
  apply le_trans (b:=roots g hh (fun u => Speed.bound g.p u.1.1 u.2 ^ 4))
  · rw [roots_eq,roots_eq]
    exact div_le_div_of_nonneg_right ((g.lot hh).mono fun a => power g.p a) (Gas.vol_pos L).le
  rw [roots_site];apply Avg.le;intro x
  have h := Speed.bill hs.frame.regular.clean.slow hh (g.n+g.n) x 4
  rw [g.length] at h
  rw [Census.forget_lot g hh (fun r => Speed.bound g.p r x^4)]
  simpa only [big,Nat.cast_ofNat] using h

end Dyson.Lag
