module
public import Dyson.Screen.Fresh
public import Dyson.Screen.Growth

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

def bill : Tick L → ℝ
  | none => 0
  | some _ => 1

def hits : Story L → ℝ
  | [] => 0
  | c::r => bill c + hits r

def effort (μ : Mesh L) (r : Story L) := hits r + r.length*μ.d

theorem hits_nn (r : Story L) : 0 ≤ hits r := by
  induction r with
  | nil => rfl
  | cons c r ih => cases c <;> simp [hits,bill] <;> linarith

theorem effort_nn (μ : Mesh L) (r : Story L) : 0 ≤ effort μ r :=
  add_nonneg (hits_nn _) (mul_nonneg (by positivity) μ.nn)

theorem hits_join (r w : Story L) : hits (r++w) = hits r + hits w := by
  induction r <;> simp_all [hits,add_assoc]

theorem effort_join (μ : Mesh L) (r w : Story L) :
    effort μ (r++w) = effort μ r + effort μ w := by
  simp only [effort,hits_join,List.length_append,Nat.cast_add];ring

theorem hits_record (B : Finset (Site L)) (r : Story L) : hits (record B r) ≤ hits r := by
  induction r generalizing B with
  | nil => rfl
  | cons c r ih =>
    rw [record,hits,hits];refine add_le_add ?_ (ih _)
    cases c with
    | none => rfl
    | some a => rw [seen];split <;> simp [bill]

theorem hits_update (B : Finset (Site L)) (r w : Story L) :
    hits (update B r w) ≤ hits r + hits w := by
  induction r generalizing B w with
  | nil => simpa [update,hits] using hits_nn w
  | cons c r ih =>
    cases w with
    | nil => simpa [update,hits] using hits_nn (c::r)
    | cons a w =>
      rw [update,hits,hits,hits,add_add_add_comm (bill c)]
      refine add_le_add ?_ (ih _ _)
      cases c <;> cases a <;> simp only [repl,spare,seen] <;> split_ifs <;> norm_num [bill]

theorem hit_bound (r : Story L) (i : Site L) : |Arc.d (roll r) i| ≤ hits r := by
  induction r generalizing i with
  | nil => simp [Arc.d,idle,hits]
  | cons c r ih =>
    rw [roll_front,hits,Arc.d,Core.follow,Int.cast_add]
    refine (abs_add_le ..).trans (add_le_add ?_ (ih _))
    cases c <;> simp [atTick,bill,Core.bond,axis,idle]; split_ifs <;> norm_num

def tariff (L : ℕ) [NeZero L] (x : ℝ) := Fintype.card (Edge L)*exp x

theorem run_exp (μ : Mesh L) (n : ℕ) (u : ℝ) :
    μ.run n (fun r => exp (u*hits r)) ≤ exp (tariff L u*(n*μ.d)) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [Mesh.front]
    simp only [hits,mul_add,exp_add,Avg.scale,Avg.mul]
    rw [Nat.cast_succ,add_mul,one_mul,mul_add,exp_add,mul_comm (exp _) (exp _)]
    apply mul_le_mul _ ih ((μ.run n).ge (fun _ => (exp_pos _).le)) (exp_pos _).le
    rw [Mesh.expand]
    simp only [bill,mul_zero,exp_zero,mul_one,sum_const,card_univ,nsmul_eq_mul,tariff]
    apply le_trans _ (add_one_le_exp _)
    linarith only [mul_nonneg μ.nn (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Edge L)))]

theorem effort_exp (μ : Mesh L) (n : ℕ) (u : ℝ) :
    μ.run n (fun r => exp (u*effort μ r)) ≤ exp ((tariff L u+u)*(n*μ.d)) := by
  rw [same μ n (G:=fun r => exp (u*hits r)*exp (u*(n*μ.d)))
    (fun r hr => by rw [effort,hr,mul_add,exp_add]),Avg.mul,add_mul,exp_add]
  exact mul_le_mul_of_nonneg_right (run_exp _ _ _) (exp_pos _).le

end Dyson.Screen
