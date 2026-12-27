module
public import Dyson.Rotation.Overlap
public import Dyson.Rotation.Change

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

theorem occ_nn (c : Tick L) (B : SetL L) : 0 ≤ occ c B := by
  cases c
  · exact le_rfl
  exact add_nonneg (Ledger.one_nn _) (Ledger.one_nn _)

@[simp] theorem send_card (B : SetL L) (c : Tick L) : (send B c).card = B.card :=
  card_image_of_injective _ (Gas.swap c).injective

theorem occ_send (c : Tick L) (B : SetL L) : occ c (send B c) = occ c B := by
  cases c with
  | none => rfl
  | some a =>
    have hx : a.1 ∈ send B (some a) ↔ tip a ∈ B := by
      simpa only [Gas.swap,Equiv.swap_apply_right] using
        (mem_send (c:=some a) (B:=B) (i:=tip a))
    have hy : tip a ∈ send B (some a) ↔ a.1 ∈ B := by
      simpa only [Gas.swap,Equiv.swap_apply_left] using
        (mem_send (c:=some a) (B:=B) (i:=a.1))
    simp only [occ,Labels.seen,hx,hy,add_comm]

theorem count_edges (f : Site L → ℝ) :
    ∑ a : Edge L, (f a.1 + f (tip a)) = 6 * ∑ i, f i := by
  rw [Fintype.sum_prod_type,sum_comm]
  have he (j : Fin 3) : ∑ i : Site L, f (tip (i,j)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (unitStep L j)) f
  simp only [sum_add_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast;ring

theorem insert_bound (hμ : Slow μ) (n : ℕ) (h : ℝ) (a : Edge L) :
    μ.run (n+(n+1)) (fun r => color h (some a::r) (occ (some a))) ≤
      2 * μ.run ((n+1)+(n+1)) (fun r => color h r (occ (some a))) := by
  simp only [color,travel_front,Avg.sum,Avg.scale,trace_step]
  let f B := exp (-h)^(B:SetL L).card * occ (some a) B *
    cross μ (n+1) (n+1) B B
  have he (B : SetL L) : f (carry [some a] B) = exp (-h)^B.card * occ (some a) B *
      cross μ (n+1) (n+1) (send B (some a)) (send B (some a)) := by
    simp only [f,carry,Equiv.coe_fn_mk,send_card,travel_front,travel_nil,occ_send]
  change _ ≤ 2 * ∑ B, f B
  rw [two_mul]
  conv => rhs;lhs;rw [← Equiv.sum_comp (carry [some a])]
  rw [← sum_add_distrib]
  apply sum_le_sum;intro B _
  rw [he]
  exact (mul_le_mul_of_nonneg_left (cross_bound hμ n _ _)
    (mul_nonneg (by positivity) (occ_nn (some a) B))).trans_eq (mul_add ..)

end Dyson.Rotation
