module
public import Dyson.Stride.Miss

@[expose] public section
noncomputable section
namespace Dyson.Stride
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Rotation
open Dyson.Collision (spec_le spec_nn euler spec_add mean_abs spectral_mono dampStep)
open Dyson.Cubic (mean mean_sub mean_const mode_zero intCube mode_abs)
open Dyson.Thermal (heat spectral)
open Dyson.Flat (P P_pos P_one P_mul P_sub P_zero shade shade_total shade_nn P_lip)
open Dyson.Flood
open Dyson.Reservoir
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y Z : M (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}
variable {f g : Site L → ℝ}
variable {R T W : M (Site L)} {b₀ : Site L → ℝ}
variable {O Q : Site L → M (Site L)} {d₁ : Site L → SetL L} {H : ℝ}
variable {b₂ f₀ f₁ : Site L → ℝ} {u₀ u₁ : ℝ}
variable {cost₁ cost₂ : ℕ → ℝ} {width width' : ℝ} {τ : Equiv.Perm (Site L)}

variable {g₀ : Grid L s} {a₀ : Play L}

def waste (g : Grid L s) (j : ℕ) (a : Play L) (x : Site L) :=
  max (P g.p ((2*j+1)*g.n) (label g a x) x - trip g j a x (label g a x) x) 0

def eulerFee (g : Grid L s) (j : ℕ) := 144*(((j:ℝ)+1)*s)*g.p.d

theorem projected (g : Grid L s) (a : Play L) (j : ℕ) (x : Site L) :
    heat (((j:ℝ)+1)*s-s/2) (disp (upper g a) x) - trip g j a x (label g a x) x ≤
      waste g j a x + eulerFee g j := by
  have he : (↑((2*j+1)*g.n):ℝ)*g.p.d = ((j:ℝ)+1)*s-s/2 := by
    push_cast;linear_combination (2*j+1)*g.dur
  have hp : x + reduce L (disp (upper g a) x) = label g a x := landing g.lower _ _
  have hl := Flat.P_lower g.p ((2*j+1)*g.n) hp
  rw [he] at hl
  have hd := g.p.hd
  have hk : 144*↑((2*j+1)*g.n)*g.p.d^2 ≤ eulerFee g j := by
    unfold eulerFee
    linarith only [congrArg (fun u => u*g.p.d) he,mul_nonneg g.time.le hd.le]
  exact le_trans (by linarith only [hl,hk]) (add_le_add (le_max_left _ _) le_rfl)

theorem under (ha : onGrid g₀ a₀) (hs : 2 ≤ s) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (J : ℕ) (x : Site L) :
    max (Influx.reference s z J x (upper g₀ a₀) - charged g₀ z x a₀) 0 ≤
      Influx.capacity s * Labels.seen x a₀.2 +
      ∑ j ∈ range J, (waste g₀ j a₀ x + eulerFee g₀ j) := by
  have hc := (Influx.capacity_pos g₀.time).le
  have hm (j : ℕ) : 0 ≤ waste g₀ j a₀ x + eulerFee g₀ j := by
    have hd := g₀.p.hd
    have ht := g₀.time
    exact add_nonneg (le_max_right ..) (by unfold eulerFee;positivity)
  have hy := sum_nonneg (s:=range J) fun j _ => hm j
  apply max_le _ (add_nonneg (mul_nonneg hc (show 0 ≤ Labels.seen x a₀.2 from Ledger.one_nn _)) hy)
  by_cases hx : x ∈ a₀.2
  · have hf := Influx.reference_test hs (Set.Ico_subset_Icc_self hz) J (L:=L)
    have hu : Labels.seen x a₀.2 = 1 := by simp [Labels.seen,Ledger.one,hx]
    rw [hu,mul_one]
    exact le_trans (sub_le_self _ (charged_nn hz g₀ x a₀)) ((le_abs_self _).trans
      ((hf.size ..).trans (le_add_of_nonneg_right hy)))
  have he : Labels.seen x a₀.2 = 0 := by simp [Labels.seen,Ledger.one,hx]
  rw [he,mul_zero,zero_add,charged,Labels.complements,he,sub_zero,one_mul]
  change _ - toll g₀.p a₀.2 x z (upper g₀ a₀) (lower g₀ a₀) ≤ _
  apply le_trans (sub_le_sub le_rfl (faithful_lower g₀.p ha.round hz hx J))
  rw [Influx.reference,← sum_sub_distrib]
  apply sum_le_sum;intro j _
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (projected g₀ a₀ j x) (pow_nonneg hz.1 _)).trans
    (mul_le_of_le_one_left (hm j) (pow_le_one₀ hz.1 hz.2.le))

end Dyson.Stride
