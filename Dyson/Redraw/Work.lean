module
public import Dyson.Redraw.Chain

@[expose] public section
noncomputable section
namespace Dyson.Redraw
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
open Dyson.Growth
open Dyson.Core.Dilute (Cmag Cmag_pos)
open Dyson.Screen (Grid)
open Dyson.Rotation
open Dyson.Census
open Dyson.Palm
open Dyson.Shell (axis sideCost residual axis_abs)
open Core.Arc (raw splice splice_work raw_rear)
open Dyson.Energy (deviation fee)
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
variable {hh : 0 ≤ h} {T₀ : Finset (Site L)} {G₁ : Grid L s}
variable {S : Finset (Site L)} {α : Type} [Fintype α] [DecidableEq α]
variable {V : Play L → ℝ} {W₁ : Story L → ℝ} {O : ℕ → Prop}
variable {T' : Edge L → ℝ}
variable {F₁ : Story L → ℝ} {F₂ : Tick L → ℝ} {n₁ : ℕ} {hh₀ : 0 ≤ h}

def inflation (L : ℕ) [NeZero L] (s : ℝ) := Gas.vol L*(1+2*s)
theorem inflation_pos (L : ℕ) [NeZero L] (hs : 0 ≤ s) :
    0 < inflation L s := by unfold inflation;have := Gas.vol_pos L;positivity

theorem work_eq (μ : Mesh L) (r : Story L) (i : Site L) (n : ℕ) :
    restEnergy μ n r i = 2*work (raw (roll r) {i}) - 2*(n*μ.d)*(Gas.vol L-1) := by
  have he : ∑ j, Arc.step (roll r) {i} j ^2 =
      ∑ j ∈ univ.erase i, ((disp r j).1:ℝ)^2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [Arc.step,mem_singleton,ite_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_add]
    apply sum_congr rfl;intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1];rfl
  have hc : 1 ≤ Fintype.card (Site L) := Fintype.card_pos
  rw [restEnergy,Arc.raw_work,he]
  simp only [lead,sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
    Nat.cast_sub hc,Nat.cast_one,Gas.vol]
  ring

theorem price (μ : Mesh L) (n : ℕ) (i : Site L) (ht : (n:ℝ)*μ.d ≤ s) (r : Story L) :
    |restEnergy μ n r i| ≤ inflation L s * exp (2*hits r) := by
  have hn := hits_nn r;have hd := μ.nn
  have hs : 0 ≤ s := (show 0 ≤ (n:ℝ)*μ.d by positivity).trans ht
  have hu : 1 ≤ exp (2*hits r) := one_le_exp_iff.mpr (by positivity)
  have hv : hits r^2 ≤ exp (2*hits r) := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ hn (by linarith only [add_one_le_exp (hits r)]) 2
  have he (j : Site L) : |lead μ n (disp r j)| ≤ (1+2*s)*exp (2*hits r) := by
    have hx : |((disp r j).1:ℝ)| ≤ hits r := hit_bound r j
    have hy := (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans hv
    rw [sq_abs] at hy
    unfold lead;rw [abs_le]
    constructor <;> linarith only [hy,sq_nonneg ((disp r j).1:ℝ),mul_nonneg
      (Nat.cast_nonneg n) hd,ht,le_mul_of_one_le_right hs hu,(exp_pos (2*hits r))]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ _ (fun j _ => he j)).trans
  rw [nsmul_eq_mul,inflation,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)

theorem refreshed (μ : Mesh L) (i : Site L) (r : Story L) (hr : r.length = n) :
    μ.run n (fun w => restEnergy μ n (Screen.update {i} r w) i) = deviation μ {i} r := by
  simp only [work_eq,Avg.sub,Avg.scale,Avg.const,deviation,card_singleton,Nat.cast_one]
  subst n;rfl

end Dyson.Redraw
