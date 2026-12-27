module
public import Dyson.Screen.Score
public import Dyson.Gas.Compare

@[expose] public section
noncomputable section
namespace Dyson.Screen
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}

open Dyson.Core.Layer (phase phase_pos)
open Dyson.Core.Labels (draw draw_eq draw_const draw_mono)

abbrev Play (L : ℕ) := Story L × Finset (Site L)

def density (h : ℝ) (r : Story L) := phase h (dest r)
def total (μ : Mesh L) (n : ℕ) (h : ℝ) := μ.run n (density h)
theorem lower_one (h : ℝ) (r : Story L) : 1 ≤ density h r := by
  rw [density,← roll_perm,Labels.phase_prod]
  exact one_le_prod₀ fun i _ => by apply le_add_of_nonneg_right; positivity

theorem total_ge (μ : Mesh L) (n : ℕ) (h : ℝ) : 1 ≤ total μ n h :=
  (μ.run n).ge (lower_one h)
theorem total_pos (μ : Mesh L) (n : ℕ) (h : ℝ) : 0 < total μ n h :=
  zero_lt_one.trans_le (total_ge ..)

def paintLaw (μ : Mesh L) (n : ℕ) (h : ℝ) : Avg (Story L) where
  op := {
    toFun F := μ.run n (fun r => density h r*F r) / total μ n h
    map_add' F G := by simp only [Pi.add_apply,mul_add,Avg.add,add_div]
    map_smul' t F := by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm (density _ _) t,Avg.scale,
        mul_div_assoc] }
  increasing hf := div_le_div_of_nonneg_right ((μ.run n).mono fun r =>
    mul_le_mul_of_nonneg_left (hf r) (phase_pos ..).le) (total_pos ..).le
  normalized c := by
    change μ.run n (fun r => density h r*c) / total μ n h = c
    rw [Avg.mul]; exact mul_div_cancel_left₀ _ (total_pos μ n h).ne'

def lottery (hh : 0 ≤ h) (r : Story L) : Avg (Finset (Site L)) where
  op := draw h (dest r)
  increasing hf := draw_mono hh _ (fun B _ => hf B)
  normalized := draw_const _ _

def team (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) : Avg (Play L) :=
  (paintLaw μ n h).bind (lottery hh)

variable {hh : 0 ≤ h}
theorem play_eq (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Play L → ℝ) :
    team μ n hh f = μ.run n (fun r =>
      density h r * draw h (dest r) (fun B => f (r,B))) / total μ n h := rfl

theorem play_sum (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Play L → ℝ) :
    team μ n hh f = μ.run n (fun r =>
      ∑ B, ticket (exp (-h)) B r * f (r,B)) / total μ n h := by
  rw [play_eq]
  congr 1
  apply same
  intro r _
  simp only [density,draw_eq,Finset.mul_sum,Labels.weight,← mul_assoc,
    mul_div_cancel₀ _ (phase_pos _ _).ne',ticket]

theorem play_mono {f g : Play L → ℝ}
    (hf : ∀ r : Story L, r.length = n → ∀ B, travel B r = B → f (r,B) ≤ g (r,B)) :
    team μ n hh f ≤ team μ n hh g := by
  rw [play_eq,play_eq]
  apply div_le_div_of_nonneg_right _ (total_pos ..).le
  exact μ.compare _ fun r hr => mul_le_mul_of_nonneg_left
    (draw_mono hh _ (hf r hr)) (phase_pos ..).le

theorem play_gain (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) :
    team μ n hh (fun a => gain (exp (-h)) (sheet μ a.2 a.1)) =
      μ.run n (bank μ (exp (-h))) / total μ n h := by rw [play_sum];rfl

end Dyson.Screen
