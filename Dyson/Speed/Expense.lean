module
public import Dyson.Speed.Chain

@[expose] public section
noncomputable section
namespace Dyson.Speed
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

theorem power_exp (ht : 0 ≤ t) (n : ℕ) :
    t^n ≤ (2*(n:ℝ))^n * exp (t/2) := by
  by_cases h : n=0
  · rw [h,pow_zero,pow_zero,one_mul];exact one_le_exp_iff.mpr (by positivity)
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have he : t ≤ 2*n*exp (t/(2*n)) := by
    rw [← div_le_iff₀' (by positivity)]
    linarith only [add_one_le_exp (t/(2*n))]
  apply (pow_le_pow_left₀ ht he n).trans_eq
  rw [mul_pow,← exp_nat_mul,show n*(t/(2*n)) = t/2 by field_simp]

theorem power_cost (ht : 0 ≤ t) (hs : 0 ≤ s) (n : ℕ) :
    t^n ≤ (2*s)^n + (2*(n:ℝ))^n*exp (-s)*exp t := by
  by_cases h : t ≤ 2*s
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ ht h n) (by positivity)
  rw [mul_assoc,← exp_add]
  exact le_add_of_nonneg_of_le (by positivity) ((power_exp ht n).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)))

def bound (μ : Mesh L) (r : Story L) (x : Site L) := log (boost μ univ r x)

theorem bound_nn (μ : Mesh L) (r : Story L) (x : Site L) : 0 ≤ bound μ r x :=
  log_nonneg (boost_ge ..)

theorem exp_bound (μ : Mesh L) (r : Story L) (x : Site L) :
    exp (bound μ r x) = boost μ univ r x :=
  exp_log (zero_lt_one.trans_le (boost_ge ..))

theorem left (μ : Mesh L) (r w : Story L) (x : Site L) :
    bound μ r x ≤ bound μ (r++w) x := by
  rw [← exp_le_exp,exp_bound,exp_bound];exact before ..

theorem right (μ : Mesh L) (r w : Story L) (x : Site L) :
    bound μ w x ≤ bound μ (r++w) x := by
  rw [← exp_le_exp,exp_bound,exp_bound];exact after ..

theorem jumps_bound (μ : Mesh L) (r : Story L) (x : Site L) : jumps x r ≤ bound μ r x := by
  rw [← exp_le_exp,exp_bound];exact real_charge ..

theorem abs_gain (hL : 3 ≤ L) (r : Story L) (x : Site L) : |gain r x| ≤ jumps x r := by
  rw [← Grain.gain_sum,Cuts.jumps]
  exact Cuts.bound fun _ _ _ _ => Grain.increment_le hL ..

theorem average_exp {α : Type} (ν : Avg α) (f : α → ℝ) : exp (ν f) ≤ ν (fun a => exp (f a)) := by
  have he := ν.mono fun a => add_one_le_exp (f a - ν f)
  simp only [exp_sub,Avg.add,Avg.sub,Avg.const,Avg.div,sub_self,zero_add] at he
  rwa [le_div_iff₀ (exp_pos _),one_mul] at he

theorem mean_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    μ.run r.length (fun w => jumps x (update B r w)) ≤ bound μ r x := by
  rw [← exp_le_exp,exp_bound]
  exact (average_exp ..).trans (charge ..)

theorem wind_bound (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) :
    |wind μ B r x| ≤ bound μ r x := by
  rw [Drag.wind_eq];split
  · rw [abs_zero];exact bound_nn ..
  exact (Avg.abs_le ..).trans ((Avg.mono _ fun _ => abs_gain μ.wide ..).trans (mean_bound ..))

theorem moments (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (x : Site L) (n : ℕ) :
    μ.run r.length (fun w => (jumps x (update B r w))^n) ≤
    (2*bound μ r x)^n+(2*(n:ℝ))^n := by
  have hh := (μ.run r.length).mono fun w => power_cost (Cuts.jumps_nn x (update B r w)) (bound_nn μ r x) n
  rw [Avg.add,Avg.const,Avg.scale] at hh
  apply hh.trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (charge μ B r x) (by positivity :
    0 ≤ (2*(n:ℝ))^n*exp (-bound μ r x))).trans_eq
  rw [mul_assoc,exp_neg,exp_bound,inv_mul_cancel₀ (zero_lt_one.trans_le (boost_ge ..)).ne',mul_one]

theorem bill (hm : Slow μ) (hh : 0 ≤ h) (n : ℕ) (x : Site L) (k : ℕ) :
    paintLaw μ n h (fun r => bound μ r x ^ k) ≤ (972*(n*μ.d))^k + (2*(k:ℝ))^k := by
  have hd := μ.hd
  have he := (paintLaw μ n h).mono fun r =>
    power_cost (bound_nn μ r x) (show 0 ≤ 486*(n*μ.d) by positivity) k
  simp only [exp_bound,Avg.add,Avg.const,Avg.scale,
    show 2*(486*(n*μ.d)) = 972*(n*μ.d) by ring] at he
  apply he.trans;apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (expected hm hh n univ x)
    (by positivity : 0 ≤ (2*(k:ℝ))^k * exp (-(486*(n*μ.d))))).trans_eq
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem tail (hm : Slow μ) (hh : 0 ≤ h) (n : ℕ) (x : Site L) (t : ℝ) :
    paintLaw μ n h (fun r => Ledger.one (t < bound μ r x)) ≤ exp (486*(n*μ.d)-t) := by
  apply (Visit.exp_tail _ _ _).trans
  simp only [exp_bound,sub_eq_neg_add,exp_add]
  exact mul_le_mul_of_nonneg_left (expected hm hh ..) (exp_pos _).le

end Dyson.Speed
