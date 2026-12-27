module
public import Dyson.Alarm.Mean
public import Dyson.Flood.Alias

@[expose] public section
noncomputable section
namespace Dyson.Alarm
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
open Dyson.Speed
open Dyson.Core.Bridge (Apart)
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
variable {S T₀ : Finset (Site L)} {D₀ : ℕ} {M₀ : ℝ} {ι : Site L → Site L}

def Quiet (x : Site L) (r : Story L) := ∀ c ∈ r, strike c x = 0

def bet (z : ℝ) (x : Site L) : Story L → ℝ
  | [] => 1
  | c::r => (1+z*strike c x)*bet z x r

theorem bet_ge (hz : 0 ≤ z) (x : Site L) (r : Story L) : 1 ≤ bet z x r := by
  induction r with
  | nil => exact le_rfl
  | cons c r ih =>
    rw [bet]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_nonneg hz (strike_nn ..))) ih

theorem bet_nn (hz : 0 ≤ z) (x : Site L) (r : Story L) : 0 ≤ bet z x r :=
  zero_le_one.trans (bet_ge hz x r)

theorem strike_ge (hc : strike c x ≠ 0) : 1 ≤ strike c x := by
  cases c with
  | none => simp [strike_none] at hc
  | some a =>
    rw [strike_some];apply ends_iff
    by_contra! ht;simp [strike_some,ends,Ledger.one,ht] at hc

theorem bet_large (hz : 0 ≤ z) (hq : ¬ Quiet x r) : z ≤ bet z x r := by
  induction r with
  | nil => exact False.elim (hq (by simp [Quiet]))
  | cons c r ih =>
    rw [bet]
    by_cases he : strike c x = 0
    · rw [he,mul_zero,add_zero,one_mul]
      exact ih (fun h => hq (by simpa [Quiet,he] using h))
    apply le_trans _ (le_mul_of_one_le_right
      (add_nonneg zero_le_one (mul_nonneg hz (strike_nn ..))) (bet_ge hz x r))
    exact (le_mul_of_one_le_right hz (strike_ge he)).trans (le_add_of_nonneg_left zero_le_one)

def bets (z : ℝ) (S : Finset (Site L)) (r : Story L) := ∏ x ∈ S, bet z x r

theorem bets_cons (z : ℝ) (S : Finset (Site L)) (c : Tick L) (r : Story L) :
    bets z S (c::r) = factor 1 z id S c * bets z S r := by simp [bets,factor,bet,prod_mul_distrib]

theorem early (hm : Slow μ) (hh : 0 ≤ h) (ha : Apart D₀ S) (hz : 0 ≤ z)
    (n k : ℕ) (hk : k ≤ n) (τ : Equiv.Perm (Site L)) :
    μ.run n (fun r => light h τ r * bets z S (r.take k)) ≤
    ((1+z*(48*μ.d))^k)^S.card * μ.run n (light h τ) := by
  induction k generalizing n τ with
  | zero => simp [bets,bet]
  | succ k ih =>
    obtain _|n := n
    · omega
    let W (c : Tick L) := μ.run n (fun r => light h τ (c::r))
    have hp (c : Tick L) : 0 ≤ W c := Avg.ge _ fun _ => light_ge ..
    have hh' (a : Edge L) : W (some a) ≤ 4*W none := by
      unfold W;rw [← Avg.scale];exact Avg.mono _ (ratio hh τ a)
    have he := factor_cost hm zero_le_one hz
      (spaced ha (ι:=id) (fun x _ => Near.self ..)) hp hh'
    rw [Mesh.front,Mesh.front,pow_succ,mul_pow,mul_assoc]
    have hh₀ : 0 ≤ ((1+z*(48*μ.d))^k)^S.card := by have := μ.hd;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left he hh₀)
    rw [← Avg.scale]
    apply Avg.mono;intro c
    simp only [List.take_succ_cons,bets_cons,mul_left_comm (light h τ _) (factor _ _ _ _ c),Avg.scale]
    rw [mul_left_comm _ (factor _ _ _ _ c)]
    apply mul_le_mul_of_nonneg_left _ (factor_nn zero_le_one hz _ _ _)
    simpa only [W,light_front] using ih n (by omega) (swap c * τ)

theorem bets_avg (hm : Slow μ) (hh : 0 ≤ h) (ha : Apart D₀ S) (hz : 0 ≤ z)
    (hk : k ≤ n) :
    team μ n hh (fun a => bets z S (a.1.take k)) ≤ exp (z*(48*(k*μ.d)))^S.card := by
  rw [marginal μ n hh (fun r => bets z S (r.take k)),div_le_iff₀ (total_pos ..)]
  have he : light h (1 : Equiv.Perm (Site L)) = Screen.density h := by
    funext r;simp [light,Screen.density]
  have ht := early hm hh ha hz n k hk 1
  rw [he] at ht
  apply ht.trans;apply mul_le_mul_of_nonneg_right _ (total_pos ..).le
  have := μ.hd
  rw [show z*(48*(k*μ.d)) = k*(z*(48*μ.d)) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (z*(48*μ.d))]) k) _

end Dyson.Alarm
