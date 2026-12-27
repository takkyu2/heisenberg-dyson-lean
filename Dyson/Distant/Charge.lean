module
public import Dyson.Distant.Match

@[expose] public section
noncomputable section
namespace Dyson.Distant
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open Dyson.Land
open Dyson.Rotation (Slow occ occ_send occ_nn)
open Dyson.Flat (P P_one P_pos P_sub shade shade_nn)
open Dyson.Cuts (Regular cuts slope tally jumps Light peak score)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
open Dyson.Channel (UnitForm coord coord_unit)
open Dyson.Calm (Grouped Envelope bound_coord)
open Dyson.Channel (free_upper)
open Dyson.Grain (gain increment axial grade mark)
open Dyson.Core.Arc (Aug drift rear kernel work)
open Dyson.Drag (wind)
open Dyson.Cuts (strike_nn)
open Dyson.Speed (boost)
open Dyson.Channel (stays Mild)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}
variable {l' p q u v : Story L} {Φ Ψ : Story L → Tick L → Story L → ℝ} {G₀ : ℝ → ℝ}
variable {A U T : M (Site L)} {e : Edge L} {z ρ : ℝ}
variable {α : Cubic.Site →+ ℝ} {t₀ : ℝ}
variable {p₀ q₀ v₀ : Cubic.Site} {j₀ : Fin 3}
variable {Z W : Finset (Site L)} {τ : Equiv.Perm (Site L)} {g : Site L → ℝ}

def agree (B D : Finset (Site L)) (r w : Story L) (i : Site L) : Prop :=
  disp (update B r w) i = disp (update D r w) i

theorem fee (hL : 3 ≤ L) (hd : 0 < d) (i : Site L) (B D : Finset (Site L))
    (r w : Story L) :
    |gain (update B r w) i - gain (update D r w) i| ≤
    d*(jumps i (update B r w)^2 + jumps i (update D r w)^2) +
    (1/d)*Ledger.one (¬ agree B D r w i) := by
  rw [Ledger.one];split
  next hn =>
    rw [mul_one]
    apply (abs_sub ..).trans
    apply (add_le_add (Speed.abs_gain hL ..) (Speed.abs_gain hL ..)).trans
    generalize jumps i (update B r w) = x
    generalize jumps i (update D r w) = y
    field_simp
    linarith only [sq_nonneg (d*x-1/2),sq_nonneg (d*y-1/2)]
  next h =>
    rw [gain,gain,show disp (update B r w) i = disp (update D r w) i from not_not.mp h,
      sub_self,abs_zero,mul_zero,add_zero]
    positivity

def expense (A δ T : ℝ) := δ*(8*A^2+32)+(1/δ)*T

theorem expense_nn (hd : 0 < d) (ht : 0 ≤ t) (A : ℝ) :
    0 ≤ expense A d t := by unfold expense;positivity

theorem compare (g : Regular μ D r K) (hi : i ∉ B)
    (h : Remote B D i R r) (hρ : Mild K ρ) (hd : 0 < d)
    (hc : Speed.bound μ r i ≤ C) :
    |wind μ B r i-wind μ D r i| ≤ expense C d (error μ r K ρ R) := by
  have hj : i ∉ D := fun he => hi (h.1 he)
  rw [Drag.wind_eq,Drag.wind_eq,ite_eq_right hi,ite_eq_right hj]
  apply (Avg.difference ..).trans
  apply ((μ.run r.length).mono (fee μ.wide hd i B D r)).trans
  rw [Avg.add,Avg.scale,Avg.scale,Avg.add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hd.le
    apply (add_le_add (Speed.moments μ B r i 2) (Speed.moments μ D r i 2)).trans
    push_cast
    linarith only [pow_le_pow_left₀ (Speed.bound_nn μ r i) hc 2]
  exact mul_le_mul_of_nonneg_left (mismatch g hj h hρ) (by positivity)

theorem individual (hL : 3 ≤ L) (i : Site L) (B D : Finset (Site L)) (r w : Story L) :
    ∑ j, |Ledger.one (dest (update B r w) i = j) - Ledger.one (dest (update D r w) i = j)| ≤
      2 * Ledger.one (¬ agree B D r w i) := by
  by_cases he : agree B D r w i
  · have hh : dest (update B r w) i = dest (update D r w) i := by
      rw [← landing hL,← landing hL (update D r w)];exact congrArg _ (congrArg (reduce L) he)
    rw [hh]
    simp only [sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (one_nn _)
  apply (sum_le_sum (s:=univ) (fun j _ => abs_sub
    (Ledger.one (dest (update B r w) i = j)) (Ledger.one (dest (update D r w) i = j)))).trans
  simp only [abs_of_nonneg (one_nn _),sum_add_distrib]
  have hs (x : Site L) : ∑ j, Ledger.one (x = j) = 1 := by simp [Flat.one_zero]
  rw [hs,hs,Ledger.one,ite_eq_left he];norm_num

theorem row (g : Regular μ D r K) (hi : i ∉ D)
    (h : Remote B D i R r) (hρ : Mild K ρ) :
    ∑ j, |course μ B r i j-course μ D r i j| ≤ 2*error μ r K ρ R := by
  simp only [course,Matrix.of_apply]
  apply (sum_le_sum (fun j _ => Avg.difference ..)).trans
  rw [← Avg.sum]
  apply ((μ.run r.length).mono (individual μ.wide i B D r)).trans
  rw [Avg.scale]
  exact mul_le_mul_of_nonneg_left (mismatch g hi h hρ) (by norm_num)

end Dyson.Distant
