module
public import Dyson.Flood.Array

@[expose] public section
noncomputable section
namespace Dyson.Flood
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

def pulse (μ : Mesh L) (ds : Site L → SetL L) (c : Tick L) :=
  fun x => gate μ (ds x) c

theorem edge_fee (μ : Mesh L) (n : ℕ) (c : Tick L) (ds es : Site L → SetL L)
    (hx : ∀ x i, 0 ≤ X x i) (w : Edge L → ℝ)
    (hw : ∀ a i, ∑ x, X x i * |rate μ (ds x) c a-rate μ (es x) c a| ≤ w a) :
    loss (sail X (pulse μ ds c) * P μ n) (sail X (pulse μ es c) * P μ n) ≤
      2 * shade μ n * ∑ a, w a := by
  rw [sail_right,sail_right]
  apply (fixed _ _ _ hx).trans
  have he (a : Edge L) : ∑ i, ends a i = 2 := by
    simp [ends,Flat.one_zero,sum_add_distrib];norm_num
  apply le_trans (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (row_transition μ (ds x) (es x) c n i) (hx x i))
  simp only [Finset.mul_sum,← mul_assoc (X _ _) _ (shade μ n * ends _ _)]
  have hu (i : Site L) :
      (∑ x, ∑ a, X x i * |rate μ (ds x) c a - rate μ (es x) c a| * (shade μ n * ends a i))
        ≤ ∑ a, w a * (shade μ n * ends a i) := by
    rw [sum_comm];apply sum_le_sum;intro a _;rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw a i) (mul_nonneg (shade_nn ..) (ends_nn ..))
  apply le_trans (sum_le_sum fun i _ => hu i)
  rw [sum_comm]
  apply sum_le_sum;intro a _
  rw [← Finset.mul_sum,← Finset.mul_sum,he];exact le_of_eq (by ring)

theorem common_fee (μ : Mesh L) (n : ℕ) (c : Tick L) (B : SetL L)
    (hx : ∀ x i, 0 ≤ X x i) (ht : ∀ i, traffic X i ≤ H) (hH : 0 ≤ H) :
    loss (X*gate μ B c * P μ n) (X * P μ (1+n)) ≤
      2 * shade μ n * (H*base μ B c) := by
  have hw (a : Edge L) (i : Site L) :
      ∑ x, X x i * |rate μ B c a - rate μ ∅ c a| ≤ H * |rate μ B c a - μ.d| := by
    rw [← Finset.sum_mul,empty_rate];exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)
  have he := edge_fee μ n c (fun _ => B) (fun _ => ∅) hx (fun a => H*|rate μ B c a - μ.d|) hw
  unfold pulse at he
  simp only [sail_const,empty_gate,Matrix.mul_assoc,P_mul,← Finset.mul_sum] at he
  rw [Matrix.mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (base_bound μ B c) hH) (mul_nonneg (by norm_num) (shade_nn ..)))

def tag (B : SetL L) (τ : Equiv.Perm (Site L)) (x : Site L) := insert (τ x) B

theorem tag_fee (μ : Mesh L) (n : ℕ) (c : Tick L) (B : SetL L) (τ : Equiv.Perm (Site L))
    (hx : cap X C) (ht : ∀ i, traffic X i ≤ H) (hH : 0 ≤ H) :
    loss (sail X (pulse μ (tag B τ) c) * P μ n) (X * P μ (1+n)) ≤
      2 * shade μ n * (C*addition μ c + H*base μ B c) := by
  have hc := (hx 0 0).1.trans (hx 0 0).2
  have hw (a : Edge L) (i : Site L) :
      ∑ x, X x i * |rate μ (tag B τ x) c a - rate μ B c a| ≤
        C*(4*μ.d+2*Ledger.one (c=some a)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (all_varies μ B c a τ) hc)
    rw [Finset.mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hx x i).2 (abs_nonneg _)
  have he := edge_fee μ n c (tag B τ) (fun _ => B) (fun x i => (hx x i).1)
    (fun a => C*(4*μ.d+2*Ledger.one (c=some a))) hw
  have hh : (∑ a : Edge L, C*(4*μ.d+2*Ledger.one (c=some a))) = C*addition μ c := by
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum _ _ (2:ℝ),single,sum_const,card_univ,
      nsmul_eq_mul,addition];ring
  rw [hh] at he
  rw [mul_add]
  exact (via ..).trans (add_le_add he (common_fee μ n c B (fun x i => (hx x i).1) ht hH))

end Dyson.Flood
