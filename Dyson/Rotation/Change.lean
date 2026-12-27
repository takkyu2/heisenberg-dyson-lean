module
public import Dyson.Rotation.Ticket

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

def spin (m : ℕ) (a : Play L) : Play L :=
  (a.1.drop m ++ a.1.take m,travel a.2 (a.1.take m))

theorem exchange (μ : Mesh L) (m n : ℕ) (hh : 0 ≤ h) (f : Play L → ℝ) :
    (team μ (m+n) hh) (fun a => f (spin m a)) = team μ (m+n) hh f := by
  rw [play_sum,play_sum]
  congr 1
  rw [Mesh.join,Nat.add_comm m n,Mesh.join,Mesh.commute]
  apply same;intro w _
  apply same;intro r hr
  conv => rhs;rw [← Equiv.sum_comp (carry r)]
  simp only [spin,← hr,List.drop_left,List.take_left,carry,Equiv.coe_fn_mk,ticket_rotate]

theorem reflect (μ : Mesh L) (n : ℕ) (hh : 0 ≤ h) (f : Play L → ℝ) :
    team μ n hh (fun a => f (a.1.reverse,a.2)) = team μ n hh f := by
  rw [play_sum,play_sum,← μ.reverse n (fun r => ∑ B, ticket (exp (-h)) B r * f (r,B))]
  simp only [ticket_reverse]

end Dyson.Rotation
