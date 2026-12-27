module
public import Dyson.Rotation.Transport

@[expose] public section
noncomputable section
namespace Dyson.Rotation
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Core.Revelation (Closed inside vacancy part_vacancy domain)
open Dyson.Core.Layer (phase phase_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}

theorem roll_split (B : Finset (Site L)) (r w : Story L) :
    kernel (raw (roll (r++w)) B) =
      kernel (raw (roll r) B) * kernel (raw (roll w) (travel B r)) := by
  rw [roll_join,raw_splice,splice_kernel];rfl

theorem rotate_void (hr : Closed (roll (r++w)) B) (z : ℝ) :
    vacancy (roll (w++r)) z 0 (travel B r) = vacancy (roll (r++w)) z 0 B := by
  change travel B (r++w) = B at hr
  rw [travel_join] at hr
  simp only [Revelation.vacancy,wire_zero,← raw_kernel,roll_split,hr]
  rw [← Matrix.smul_mul,det_one_sub_mul_comm,Matrix.mul_smul]

theorem ticket_rotate (z : ℝ) (B : Finset (Site L)) (r w : Story L) :
    ticket z (travel B r) (w++r) = ticket z B (r++w) := by
  rw [ticket,ticket,← roll_perm,← roll_perm (r++w),part_vacancy,part_vacancy]
  simp only [rotate_fixed,rotate_count,travel_card]
  split
  · next h => rw [rotate_void h]
  rfl

theorem kernel_back (hr : Closed (roll r) B) :
    kernel (raw (roll r.reverse) B) = (kernel (raw (roll r) B))ᵀ := by
  ext i j
  rw [Matrix.transpose_apply,raw_row,raw_row,roll_perm,roll_perm]
  obtain ⟨k,rfl⟩ := (dest r).surjective i
  have hi : dest r k ∈ B ↔ k ∈ B := by
    change travel B r = B at hr
    simpa only [hr] using (mem_travel (r:=r) (B:=B) (i:=k))
  by_cases hk : k = j
  · subst j; simp [hi,dest_reverse]
  simp [dest_reverse,hk,Ne.symm hk]

theorem ticket_reverse (z : ℝ) (B : Finset (Site L)) (r : Story L) :
    ticket z B r.reverse = ticket z B r := by
  rw [ticket,ticket,← roll_perm,← roll_perm r,part_vacancy,part_vacancy]
  simp only [reverse_fixed,reverse_count]
  split
  · next h =>
    simp only [Revelation.vacancy,wire_zero,← raw_kernel,kernel_back h]
    conv => rhs; rw [← det_transpose]
    simp only [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one]
  rfl

end Dyson.Rotation
