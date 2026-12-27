module
public import Dyson.Screen.Seam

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

def hybrid (μ : Mesh L) (B : Finset (Site L)) (f : Story L → Aug (Site L) → ℝ) (m n : ℕ) :=
  μ.run m fun r => μ.run n fun w => f (record B (r++w)) (bind μ B r w)

def price (L : ℕ) [NeZero L] (K s : ℝ) := defect L * exp (K+(tariff L K + K)*s)
variable {f : Story L → Aug (Site L) → ℝ} {K : ℝ}

theorem Accepted.step (hf : Accepted μ B f K) (hs : (m+n:ℕ)*μ.d ≤ s) :
    |hybrid μ B f (m+1) n - hybrid μ B f m (n+1)| ≤ price L K s*μ.d^2 := by
  have hp : 0 ≤ defect L*μ.d^2 := by unfold defect; positivity
  have ha : 0 ≤ tariff L K + K := add_nonneg (by unfold tariff;positivity) hf.1
  rw [hybrid,hybrid,Mesh.back]
  simp only [Mesh.front,μ.swap (μ.run n)]
  apply (Avg.difference ..).trans
  apply le_trans (b:=μ.run m fun r => μ.run n fun w =>
    defect L*μ.d^2*exp (K*(1+effort μ r+effort μ w)))
  · apply Avg.mono;intro r
    exact (Avg.difference ..).trans ((μ.run n).mono fun w => hf.local r w)
  simp only [Avg.scale,mul_add,mul_one,exp_add,Avg.mul]
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left (effort_exp μ m K) (exp_pos K).le)
    (effort_exp μ n K) ((μ.run n).ge fun _ => (exp_pos _).le) (by positivity)
  rw [← exp_add,← exp_add] at hb
  refine (mul_le_mul_of_nonneg_left hb hp).trans ?_
  rw [price,mul_right_comm (defect L) (exp _)]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [exp_le_exp,add_assoc,← mul_add (tariff L K + K),← add_mul (m:ℝ)]
  push_cast at hs
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs ha) _

theorem Accepted.telescope (hf : Accepted μ B f K) (hs : (m+n:ℕ)*μ.d ≤ s) :
    |hybrid μ B f m n - hybrid μ B f 0 (m+n)| ≤ m*(price L K s*μ.d^2) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add] at hs ⊢
    have ht : (m+n:ℕ)*μ.d ≤ s := le_trans (by push_cast;linarith [μ.nn]) hs
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact (abs_sub_le _ _ _).trans (add_le_add (hf.step ht) (ih (n:=n+1) hs))

theorem Accepted.total (hf : Accepted μ B f K) (hs : n*μ.d ≤ s) :
    |μ.run n (fun r => f (record B r) (raw (roll r) B)) -
      μ.run n (fun r => f (record B r) (sheet μ B r))| ≤ n*(price L K s*μ.d^2) := by
  simpa only [hybrid,Mesh.run_zero,List.append_nil,List.nil_append,bind,sheet_nil,idle_finish,
    roll_nil,travel_nil,idle_sheet,Nat.add_zero] using hf.telescope (m:=n) (n:=0) hs

end Dyson.Screen
