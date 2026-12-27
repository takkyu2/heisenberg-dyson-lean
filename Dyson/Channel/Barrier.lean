module
public import Dyson.Channel.Move

@[expose] public section
noncomputable section
namespace Dyson.Channel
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
open Dyson.Cuts (Regular cuts slope tally jumps)
open Dyson.Flat (P_mul P_zero P_lip P_upper)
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

def weight (K ρ : ℝ) := 60*ρ^2*allowance K

def value (μ : Mesh L) (ρ : ℝ) (B : Finset (Site L)) (r : Story L) (i : Site L) :=
  1 + 4*ρ*consume μ B r i

theorem value_ge (hρ : 0 ≤ ρ) (μ : Mesh L) (B : Finset (Site L)) (r : Story L) (i : Site L) :
    1 ≤ value μ ρ B r i :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (consume_nn ..))

theorem value_le (hρ : 0 ≤ ρ) (h : Regular μ B r K) (hi : i ∉ B) :
    value μ ρ B r i ≤ 1+4*ρ*allowance K :=
  add_le_add_right (mul_le_mul_of_nonneg_left (consume_bound h hi) (by positivity)) _

theorem tilted_increment (h : UnitForm α) (hL : 3 ≤ L) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hC : 1 ≤ C) (ht : 1 ≤ t) (ht' : t ≤ 1+4*ρ*C) (c : Tick L) (i : Site L) :
    exp (ρ*α (inc c i))*t ≤ t + ρ*α (inc c i) + (10*ρ^2*C)*strike c i := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  rcases idle_if c i with he|he
  · rw [he,map_zero,mul_zero,exp_zero,one_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Cuts.strike_nn ..))
  have hz : |ρ*α (inc c i)| ≤ ρ := by
    rw [abs_mul,abs_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ (h.steps hL ..)
  have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hz.trans hρ'))).2
  have hy := (abs_le.mp (abs_exp_sub_one_le (hz.trans hρ'))).2
  have hw := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hw
  have hu : (exp (ρ*α (inc c i))-1)*(t-1) ≤ 2*ρ*(4*ρ*C) :=
    mul_le_mul (by linarith only [hy,hz]) (by linarith only [ht']) (by linarith) (by positivity)
  linarith only [hu,hw,hx,sq_nonneg ρ,le_mul_of_one_le_right (sq_nonneg ρ) hC,
    le_mul_of_one_le_right (show 0 ≤ 10*ρ^2*C by positivity) he]

theorem weight_nn (hk : 0 ≤ K) (ρ : ℝ) : 0 ≤ weight K ρ :=
  mul_nonneg (by positivity) (zero_le_one.trans (allowance_ge hk))

def Mild (K ρ : ℝ) := 0 ≤ ρ ∧ ρ ≤ 1 ∧ 10*ρ*allowance K ≤ 1

theorem Mild.small (h : Mild K ρ) (g : Regular μ B r K) (hi : i ∉ B) :
    value μ ρ B r i ≤ 2 := by
  linarith only [value_le h.1 g hi,h.2.2]

theorem remain (hi : i ∉ B) (c e : Tick L) : swap (repl B c e) i ∉ send B c := by
  rw [← send_repl B c e,mem_send];exact hi

theorem value_act (μ : Mesh L) (ρ : ℝ) (B : Finset (Site L)) (r : Story L) (c : Tick L)
    (i : Site L) :
    μ.atom (fun e => value μ ρ (send B c) r (swap (repl B c e) i)) =
      value μ ρ B (c::r) i - 4*ρ*source μ B c i := by
  simp only [value,consume_front,Avg.add,Avg.const,Avg.scale,gate_act]
  ring

theorem tail_regular (h : Regular μ B (c::r) K) : Regular μ (send B c) r K := by
  have he := Cuts.Regular.right (r:=[c]) (w:=r) h
  rwa [travel_front,travel_nil] at he

theorem exponential (h : UnitForm α) (g : Regular μ B (c::r) K)
    (hi : i ∉ B) (hρ : Mild K ρ) :
    μ.atom (fun e => exp (ρ*α (inc (repl B c e) i)) *
      value μ ρ (send B c) r (swap (repl B c e) i)) ≤
    exp (weight K ρ*μ.d)*value μ ρ B (c::r) i := by
  have hp := hρ.1
  have hc := allowance_ge g.nn
  have hn : 0 ≤ allowance K := zero_le_one.trans hc
  have ht := μ.atom.mono (fun e => tilted_increment h μ.wide hp hρ.2.1 hc
    (value_ge hp μ (send B c) r (swap (repl B c e) i))
    (value_le hp (tail_regular g) (remain hi c e)) (repl B c e) i)
  rw [Avg.add,Avg.add,value_act,Avg.scale,Avg.scale] at ht
  apply ht.trans
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (h.average μ B c i)).2 hp
  have hb := mul_le_mul_of_nonneg_left (mean_strike μ B c i)
    (show 0 ≤ 10*ρ^2*allowance K by positivity)
  have hd := mul_le_mul_of_nonneg_right hρ.2.2 (mul_nonneg hp (source_nn μ B c i))
  have hh := le_mul_of_one_le_right (mul_nonneg (weight_nn g.nn ρ) μ.nn)
    (value_ge hp μ B (c::r) i)
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (zero_le_one.trans (value_ge hp μ B (c::r) i)))
  unfold weight at hh ⊢
  linarith only [ha,hb,hd,hh,mul_nonneg hp (source_nn μ B c i)]

end Dyson.Channel
