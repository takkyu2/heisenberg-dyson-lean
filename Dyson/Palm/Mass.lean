module
public import Dyson.Palm.Flag

@[expose] public section
noncomputable section
namespace Dyson.Palm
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

theorem ways_le (hc : Clean G₁ hh C) (e : Edge L) (Z D : Finset (Site L)) (he : D.card+k=n) :
    G₁.lot hh (fun a => accent G₁.p e a.1*ways Z k D a.2) ≤
    (Z.card:ℝ)^k * ((2*2^n)*(n*Census.cost s)^n) := by
  induction k generalizing D with
  | zero =>
    rw [Nat.add_zero] at he
    rw [pow_zero,one_mul,← he];exact accent_pins hc e _
  | succ k ih =>
    simp only [ways,Finset.mul_sum,Avg.sum]
    apply (sum_le_card_nsmul _ _ ((Z.card:ℝ)^k * ((2*2^n)*(n*Census.cost s)^n))
      (fun x hx => ih (insert x D) (by rw [card_insert_of_notMem (mem_sdiff.mp hx).2];omega))).trans
    rw [nsmul_eq_mul,pow_succ',mul_assoc (Z.card:ℝ) ((Z.card:ℝ)^k)]
    have ht := Census.cost_pos G₁.time
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (show Z \ D ⊆ Z from sdiff_subset)) (by positivity)

def overcrowd (s : ℝ) := (2*2^height s)*exp (-(height s:ℝ))

theorem overcrowd_fast : Fast overcrowd := by
  have ht : 0 < 1-log 2 := sub_pos.mpr (by
    rw [Real.log_lt_iff_lt_exp (by norm_num)];linarith only [Real.exp_one_gt_d9])
  apply ((quick ht 0).const 2).mono
  filter_upwards with s
  unfold overcrowd
  rw [abs_of_nonneg (by positivity),mul_assoc,← Real.rpow_natCast,Real.rpow_def_of_pos
    (by norm_num : (0:ℝ) < 2),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp];linarith only [mul_le_mul_of_nonneg_left
    (show gauge s ≤ height s from Nat.le_ceil _) ht.le]

theorem crowded_flag (hc : Clean G₁ hh C) (e : Edge L) (Z : Finset (Site L))
    (ht : 0 < t) (hn : t+height s ≤ K)
    (hv : Z.card*(height s*Census.cost s) ≤ t*exp (-1)) :
    G₁.lot hh (fun a => accent G₁.p e a.1*Ledger.one (crowded Z a.2 K)) ≤ overcrowd s := by
  apply le_of_mul_le_mul_left _ (pow_pos ht (height s))
  rw [← Avg.scale]
  apply le_trans _ ((ways_le hc e Z ∅ (k:=height s) (n:=height s) (by simp)).trans ?_)
  · apply Avg.mono;intro a;rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (accent_nn ..)
    rw [Ledger.one];split
    next h => rw [mul_one];apply ways_ge (empty_subset _) _ ht.le
              rw [card_empty,Nat.cast_zero,add_zero];exact hn.trans (le_of_lt h)
    rw [mul_zero];exact ways_nn ..
  have hp := Census.cost_pos G₁.time
  rw [overcrowd,mul_left_comm (t^_),mul_left_comm ((Z.card:ℝ)^_),← mul_pow,
    show -(height s:ℝ) = height s*(-1:ℝ) by ring,Real.exp_nat_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by positivity)

end Dyson.Palm
