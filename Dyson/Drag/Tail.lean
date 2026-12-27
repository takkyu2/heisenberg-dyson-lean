module
public import Dyson.Drag.Cancellation

@[expose] public section
noncomputable section
namespace Dyson.Drag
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

theorem tail_cost (h : Regular μ B w K) (r : Story L) :
    cuts w (fun a c _ => Flood.base μ (travel B a) c / (1+duration μ (r++a))^2) ≤
    3*K / (1+duration μ r) := by
  let v := 1+duration μ r
  have hp : 1 ≤ v := le_add_of_nonneg_right (duration_nn ..)
  have hv : 0 < v := zero_lt_one.trans_le hp
  let G (x : ℝ) := 1/(v+x)^2
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ G x := by unfold G;positivity
  have hm (x y : ℝ) (hx : 0 ≤ x) (he : x ≤ y) : G y ≤ G x := by unfold G;gcongr
  have hi := Cuts.integrated μ w G (fun x => -2/(v+x)) (fun x hx => by
    have := μ.hd
    unfold G;field_simp
    linarith only [mul_le_mul_of_nonneg_left (show μ.d ≤ v+x by linarith [μ.dt]) μ.nn])
  have ht : G 0 + cuts w (fun a _ _ => μ.d * G (duration μ a)) ≤ 3/v := by
    have hn : -2/(v+duration μ w) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg hv.le (duration_nn ..))
    have hh : G 0 ≤ 1/v := by unfold G;rw [add_zero];gcongr;nlinarith
    rw [add_zero] at hi
    simp only [div_eq_mul_inv] at hi hh hn ⊢
    linarith only [hn,hi,hh]
  apply le_trans _ ((h.weighted hg hm).trans
    ((mul_le_mul_of_nonneg_left ht h.nn).trans_eq (by change K*(3/v)=3*K/v;ring)))
  apply Cuts.mono;intro a c b _
  rw [duration_join,← add_assoc];unfold G v;apply le_of_eq;ring

theorem residual (h : Grouped μ B (r++w) K) (hi : i ∉ B) :
    |wind μ B (r++w) i - wind μ B r i + ∑ x ∈ travel B r, mark μ r w i x| ≤
    shift K * (3*K / (1+duration μ r)) := by
  rw [delta]
  unfold mark
  rw [← Cuts.sum_over,← Cuts.add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_cost h.right.reg r) (shift_nn h.nn))
  rw [← Cuts.scale]
  apply Cuts.bound;intro a c b ht
  rw [ht,← List.append_assoc] at h
  have he := step_cost h.left.reg hi c
  rw [travel_join] at he
  have hh (f : Site L → ℝ) :
      ∑ j ∈ travel (travel B r) a, f j = ∑ j ∈ travel B r, f (dest a j) :=
    sum_image (dest a).injective.injOn
  rw [hh] at he
  rw [travel_join]
  exact he

def fare (K : ℝ) (n : ℕ) := 3*shift K*K + 2*Grain.amount K n*K

theorem fare_nn (hk : 0 ≤ K) (n : ℕ) : 0 ≤ fare K n := by
  have := shift_nn hk;have := Grain.amount_nn hk n
  unfold fare;positivity

theorem lag (h : Grouped μ B (r++w) K) (hi : i ∉ B)
    (hn : 1+duration μ (r++w) ≤ 2^n) :
    |wind μ B (r++w) i - wind μ B r i| ≤ fare K n / (1+duration μ r) := by
  have ht := residual h hi
  have hx : |∑ x ∈ travel B r, mark μ r w i x| ≤
      K * (2*Grain.amount K n / (1+duration μ r)) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum fun x hx => Grain.expand_mark h hx hn i).trans
    rw [sum_const,nsmul_eq_mul,Rotation.travel_card]
    apply mul_le_mul_of_nonneg_right h.few
    have := Grain.amount_nn h.nn n;have := duration_nn μ r;positivity
  have hl := abs_sub (wind μ B (r++w) i - wind μ B r i + ∑ x ∈ travel B r, mark μ r w i x)
    (∑ x ∈ travel B r, mark μ r w i x)
  rw [add_sub_cancel_right] at hl
  exact (hl.trans (add_le_add ht hx)).trans_eq (by unfold fare;ring)

theorem amplitude (h : Grouped μ B r K) (hn : 1+duration μ r ≤ 2^n) (i : Site L) :
    |wind μ B r i| ≤ fare K n := by
  by_cases hi : i ∈ B
  · rw [blocked μ hi,abs_zero];exact fare_nn h.nn n
  simpa using lag (r:=[]) (w:=r) h hi hn

end Dyson.Drag
