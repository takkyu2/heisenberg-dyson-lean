module
public import Dyson.Rotation.Down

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

def step (μ : Mesh L) (n : ℕ) (D B : SetL L) :=
  μ.run n (fun r => Ledger.one (travel D r = B))
def cross (μ : Mesh L) (m n : ℕ) (D B : SetL L) :=
  ∑ T, step μ m D T * step μ n B T

theorem back_iff (r : Story L) (B D : SetL L) :
    travel D r.reverse = B ↔ travel B r = D := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem trace_step (μ : Mesh L) (m n : ℕ) (D B : SetL L) :
    μ.run (m+n) (fun r => Ledger.one (travel D r = B)) = cross μ m n D B := by
  rw [Mesh.join]
  simp_rw [travel_join]
  have he (r : Story L) :
      μ.run n (fun w => Ledger.one (travel (travel D r) w = B)) = step μ n B (travel D r) := by
    rw [← Mesh.reverse];simp only [back_iff,step]
  simp_rw [he]
  simp only [cross,step,← Avg.mul,← Avg.sum]
  apply same
  intro r _
  simp [Ledger.one,ite_mul]

theorem step_nn (μ : Mesh L) (n : ℕ) (B D : SetL L) : 0 ≤ step μ n B D :=
  (μ.run n).ge (fun _ => Ledger.one_nn _)

def Slow (μ : Mesh L) := (Fintype.card (Edge L):ℝ)*μ.d ≤ 1/2

theorem cross_bound (hμ : Slow μ) (n : ℕ) (D B : SetL L) :
    cross μ n (n+1) D B ≤ cross μ (n+1) (n+1) D D + cross μ (n+1) (n+1) B B := by
  simp only [cross,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  have he : step μ n D T ≤ 2 * step μ (n+1) D T := by
    have hf : step μ (n+1) D T = μ.atom fun c => step μ n (send D c) T := by
      simp only [step,Mesh.front,travel_front]
    rw [hf]
    change _ ≤ 2*μ.pull (fun c => step μ n (send D c) T)
    rw [Mesh.pull,send_nil]
    unfold Slow at hμ
    nlinarith only [mul_nonneg μ.nn (sum_nonneg (s:=univ)
      (fun a _ => step_nn μ n (send D (some a)) T)),hμ,step_nn μ n D T]
  nlinarith only [mul_le_mul_of_nonneg_right he (step_nn μ (n+1) B T),
    sq_nonneg (step μ (n+1) D T - step μ (n+1) B T)]

end Dyson.Rotation
