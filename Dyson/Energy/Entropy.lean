module
public import Dyson.Energy.Penalty

@[expose] public section
noncomputable section
namespace Dyson.Energy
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

open Core.Revelation

theorem ticket_bound (hh : 0 ≤ h) (B : Finset (Site L)) (r : Story L) :
    Screen.ticket (exp (-h)) B r ≤ 2^B.card := by
  rw [Screen.ticket,← roll_perm,part_vacancy]
  split
  next hb =>
    have he : (inside (roll r) B).card ≤ 2^B.card := by
      rw [← card_powerset]
      exact card_le_card fun _ hx => mem_powerset.mpr (mem_filter.mp hx).2
    apply le_trans _ (show ((inside (roll r) B).card:ℝ) ≤ 2^B.card by exact_mod_cast he)
    apply mul_le_of_le_one_right (by positivity)
    have hz := Labels.range hh
    apply le_trans (mul_le_of_le_one_left (vacancy_pos _ hz hb) (pow_le_one₀ hz.1 hz.2))
    rw [← hb.recover,vacancy_eq]
    simp only [seed,zero_mul,exp_zero,mul_one]
    exact (Finset.prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2))
      (fun _ _ => sub_le_self _ (by positivity))).trans_eq (by simp)
  positivity

theorem sum_boost (L : ℕ) [NeZero L] (hy : 0 ≤ t) :
    (∑ B : Finset (Site L), t^B.card) ≤ exp (t*Gas.vol L) := by
  have he := Finset.prod_add (s:=(univ : Finset (Site L))) (fun _ => t) (fun _ => (1:ℝ))
  simp only [prod_const_one,mul_one,prod_const,card_univ,powerset_univ] at he
  rw [← he,mul_comm,Gas.vol,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

theorem entropy (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Play L → ℝ)
    (hv : 2*exp (-t) ≤ K)
    (hm : ∀ B, μ.run n (fun r => exp (f (r,B))) ≤ 1) :
    team μ n hh f ≤ K*Gas.vol L+t*team μ n hh (fun a => (a.2.card:ℝ)) := by
  let D (a : Play L) := f a - t*a.2.card - K*Gas.vol L
  have hp : 0 ≤ K := (show 0 ≤ 2*exp (-t) by positivity).trans hv
  have he (r : Story L) (B : Finset (Site L)) :
      Screen.ticket (exp (-h)) B r * exp (D (r,B)) ≤
      K^B.card * exp (f (r,B)) / exp (K*Gas.vol L) := by
    unfold D;simp only [exp_sub,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    rw [mul_comm t,exp_nat_mul,← div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ 2*exp (-t) by positivity) hv B.card)
    rw [exp_neg t,← div_eq_mul_inv,div_pow]
    exact div_le_div_of_nonneg_right (ticket_bound hh ..) (by positivity)
  have hb : team μ n hh (fun a => exp (D a)) ≤ 1 := by
    rw [play_sum,div_le_iff₀ (total_pos ..),one_mul]
    apply le_trans _ (total_ge ..)
    apply ((μ.run n).mono (fun r => sum_le_sum (s:=univ) (fun B _ => he r B))).trans
    simp only [Avg.sum,Avg.div,Avg.scale,← Finset.sum_div]
    rw [div_le_iff₀ (exp_pos _),one_mul]
    exact (sum_le_sum (fun B _ => mul_le_of_le_one_right (by positivity)
      (hm B))).trans (sum_boost _ hp)
  have hx := ((team μ n hh).mono fun a => add_one_le_exp (D a)).trans hb
  simp only [D,Avg.add,Avg.const,Avg.sub,Avg.scale] at hx
  linarith only [hx]

end Dyson.Energy
