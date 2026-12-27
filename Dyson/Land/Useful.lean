module
public import Dyson.Land.Parabolic

@[expose] public section
noncomputable section
namespace Dyson.Land
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (dirs e₁ e₂ e₃)
open Dyson.Bloch (ptr reduce reduce_add reduce_sub reduce_step)
open Dyson.Gas Dyson.Screen
open Dyson.Core.Geometry
open Dyson.Flood Matrix
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Core.Pass (norm2 norm2_eq massCoeff smoothCoeff)
open Dyson.Core.Network (M Submarkov)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R : ℕ} [NeZero L] {t d h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {x y i : Site L}
variable {k l r₀ : ℕ} {K a₀ : ℝ} {f w₀ : Site L → ℝ}

def count : Finset (Site L) → Story L → ℕ
  | _,[] => 0
  | B,c::r => (if Clear B ∧ seen B c = none then 1 else 0) + count (send B c) r

def useful (μ : Mesh L) (B : Finset (Site L)) (r : Story L) := (count B r : ℝ) * μ.d
def duration (μ : Mesh L) (r : Story L) := (r.length:ℝ)*μ.d
def waste (μ : Mesh L) (B : Finset (Site L)) (r : Story L) := duration μ r - useful μ B r

theorem duration_nn (μ : Mesh L) (r : Story L) : 0 ≤ duration μ r :=
  mul_nonneg (Nat.cast_nonneg _) μ.nn

theorem useful_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    0 ≤ useful μ B r := mul_nonneg (Nat.cast_nonneg _) μ.nn

theorem useful_le (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    useful μ B r ≤ duration μ r := by
  have h : count B r ≤ r.length := by
    induction r generalizing B with
    | nil => exact le_rfl
    | cons c r ih =>
      rw [count,List.length_cons,add_comm]
      exact Nat.add_le_add (ih _) (by split <;> decide)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) μ.nn

theorem waste_nn (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    0 ≤ waste μ B r := sub_nonneg.mpr (useful_le ..)

@[simp] theorem useful_nil (μ : Mesh L) (B : Finset (Site L)) :
    useful μ B [] = 0 := by simp [useful,count]
@[simp] theorem duration_nil (μ : Mesh L) :
    duration μ [] = 0 := by simp [duration]
@[simp] theorem waste_nil (μ : Mesh L) (B : Finset (Site L)) :
    waste μ B [] = 0 := by simp [waste]

theorem useful_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    useful μ B (r++w) = useful μ B r + useful μ (travel B r) w := by
  have h : count B (r++w) = count B r + count (travel B r) w := by
    induction r generalizing B with
    | nil => simp [count]
    | cons c r ih => rw [List.cons_append,count,count,ih,travel_front,add_assoc]
  simp only [useful,h,Nat.cast_add,add_mul]

theorem duration_join (μ : Mesh L) (r w : Story L) :
    duration μ (r++w) = duration μ r+duration μ w := by simp [duration,add_mul]

theorem waste_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    waste μ B (r++w) = waste μ B r + waste μ (travel B r) w := by
  rw [waste,waste,waste,duration_join,useful_join];ring

theorem send_twice (B : Finset (Site L)) (c : Tick L) :
    send (send B c) c = B := by rw [send,send,image_image,show swap c ∘ swap c = id from
      funext (swap_swap c),image_id]

theorem send_idle (hc : seen B c = none) : send B c = B := by
  rw [← send_seen,hc,send_nil]

theorem idle_iff (B : Finset (Site L)) (c : Tick L) :
    seen (send B c) c = none ↔ seen B c = none := by
  constructor
  · intro he
    have hu := send_idle he
    rw [send_twice] at hu
    rwa [← hu] at he
  intro he;rw [send_idle he,he]

theorem useful_reverse (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    useful μ (travel B r) r.reverse = useful μ B r := by
  induction r generalizing B with
  | nil => simp
  | cons c r ih =>
    rw [List.reverse_cons,travel_front,useful_join,ih,Rotation.travel_back]
    have h : (Clear (send B c) ∧ seen (send B c) c = none) ↔ (Clear B ∧ seen B c = none) := by
      rw [idle_iff];by_cases hc : seen B c = none
      · rw [send_idle hc]
      simp [hc]
    simp only [useful,count,h,Nat.cast_add,zero_add,add_mul,add_comm]

@[simp] theorem duration_reverse (μ : Mesh L) (r : Story L) :
    duration μ r.reverse = duration μ r := by simp [duration]

theorem waste_reverse (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    waste μ (travel B r) r.reverse = waste μ B r := by rw [waste,waste,duration_reverse,useful_reverse]

def Wide (μ : Mesh L) (r : Story L) := 12*(duration μ r+22) < (L:ℝ)

theorem Wide.left (h : Wide μ (r++w)) : Wide μ r := by
  unfold Wide at *;rw [duration_join] at h;linarith only [h,duration_nn μ w]

theorem Wide.right (h : Wide μ (r++w)) : Wide μ w := by
  unfold Wide at *;rw [duration_join] at h;linarith only [h,duration_nn μ r]

theorem Wide.reverse (h : Wide μ r) : Wide μ r.reverse := by
  rwa [Wide,duration_reverse]

theorem row_bound (hm : Rotation.Slow μ) (hw : Wide μ r) (hi : i ∉ B) :
    norm2 (course μ B r i) * lengthAt (useful μ B r)^3 ≤ base := by
  induction r using List.reverseRecOn with
  | nil =>
    have ht := ((flow μ B []).packet hi).norm
    have he := l2_pos univ (course μ B [] i)
    have hk : lengthAt (useful μ B []) = 1 := by simp [lengthAt]
    rw [hk,one_pow,mul_one,norm2_eq]
    exact le_trans (by nlinarith only [ht,he]) base_ge
  | append_singleton r c ih =>
    have hp := useful_nn μ B r
    have hx := (flow μ B r).packet hi
    specialize ih hw.left
    have hh : 12*(useful μ B r+22) < L := by
      have he := hw.left;unfold Wide at he;linarith only [he,useful_le μ B r]
    rw [Flood.join,Pass.row_product,one_course,show (gate μ (travel B r) c)ᵀ =
      gate μ (travel B r) c from Matrix.ext fun j k => gate_symm μ _ _ k j,useful_join]
    by_cases ha : Clear (travel B r) ∧ seen (travel B r) c = none
    · have ht : useful μ (travel B r) [c] = μ.d := by simp [useful,count,ha]
      rw [ht];exact step_decay hm ha.1 ha.2 hp hh hx ih
    have ht : useful μ (travel B r) [c] = 0 := by simp [useful,count,ha]
    rw [ht,add_zero,← one_course]
    exact (mul_le_mul_of_nonneg_right ((flow ..).contract _) (pow_nonneg
      (zero_le_one.trans (lengthAt_ge hp)) 3)).trans ih

end Dyson.Land
