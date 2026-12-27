module
public import Dyson.Gas.Ticks

@[expose] public section
noncomputable section
namespace Dyson.Gas
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}

def aim : Fin 3 → Cubic.Site := ![e₁,e₂,e₃]

theorem aim_mem (j : Fin 3) : aim j ∈ dirs ∧ -aim j ∈ dirs := by
  fin_cases j <;> decide

theorem aim_on (L : ℕ) (j : Fin 3) : reduce L (aim j) = unitStep L j := by
  fin_cases j
  exact (reduce_step _).1
  exact (reduce_step _).2.1
  exact (reduce_step _).2.2

theorem point_aim (j : Fin 3) : ptr (aim j) = Pi.single j 1 := by
  funext i;fin_cases j <;> fin_cases i <;> decide

theorem sum_aim (F : Cubic.Site → ℝ) :
    ∑ j : Fin 3, (F (aim j)+F (-aim j)) = ∑ u ∈ dirs, F u := by
  rw [Cubic.sum_dirs,Fin.sum_univ_three];rfl

def swap : Tick L → Equiv.Perm (Site L)
  | none => 1
  | some a => Equiv.swap a.1 (tip a)

def inc : Tick L → Site L → Cubic.Site
  | none,_ => 0
  | some a,i => (if i = a.1 then aim a.2 else 0) - (if i = tip a then aim a.2 else 0)

def dest : Story L → Equiv.Perm (Site L)
  | [] => 1
  | c::r => dest r * swap c

def disp : Story L → Site L → Cubic.Site
  | [],_ => 0
  | c::r,i => inc c i + disp r (swap c i)

theorem dest_join (r w : Story L) : dest (r++w) = dest w * dest r := by
  induction r with
  | nil => simp [dest]
  | cons c r ih => simp only [List.cons_append,dest,ih,mul_assoc]

theorem disp_join (r w : Story L) (i : Site L) :
    disp (r++w) i = disp r i + disp w (dest r i) := by
  induction r generalizing i with
  | nil => simp [dest,disp]
  | cons c r ih => simp only [List.cons_append,dest,disp,ih,Equiv.Perm.mul_apply,add_assoc]

theorem swap_swap (c : Tick L) (i : Site L) : swap c (swap c i) = i := by
  cases c <;> simp [swap]

theorem inc_reverse (c : Tick L) (i : Site L) : inc c (swap c i) = -inc c i := by
  cases c with
  | none => simp [swap,inc]
  | some a =>
    by_cases h : i = a.1
    · subst i;simp [swap,inc,eq_comm]
    by_cases ht : i = tip a
    · subst i;simp [swap,inc,h,Ne.symm h]
    simp [swap,inc,Equiv.swap_apply_of_ne_of_ne h ht,h,ht]

@[simp] theorem reduce_neg (L : ℕ) (v : Cubic.Site) : reduce L (-v) = -reduce L v := by
  simpa using reduce_sub L 0 v

theorem to_dest (hL : 3 ≤ L) (c : Tick L) (i : Site L) :
    i + reduce L (inc c i) = swap c i := by
  cases c with
  | none => simp [inc,swap]
  | some a =>
    have hh := endpoints hL a
    by_cases h : i = a.1
    · subst i;simp [swap,inc,hh,aim_on];rfl
    by_cases ht : i = tip a
    · subst i;simp [swap,inc,hh.symm,aim_on];unfold tip;abel
    simp [inc,swap,Equiv.swap_apply_of_ne_of_ne h ht,h,ht]

theorem landing (hL : 3 ≤ L) (r : Story L) (i : Site L) :
    i + reduce L (disp r i) = dest r i := by
  induction r generalizing i with
  | nil => simp [dest,disp]
  | cons c r ih => rw [disp,reduce_add,← add_assoc,to_dest hL,ih,dest];rfl

theorem dest_reverse (r : Story L) (i : Site L) : dest r.reverse (dest r i) = i := by
  induction r generalizing i with
  | nil => rfl
  | cons c r ih =>
    simp only [List.reverse_cons,dest_join,dest,Equiv.Perm.mul_apply,ih,
      Equiv.Perm.one_apply,swap_swap]

theorem disp_reverse (r : Story L) (i : Site L) :
    disp r.reverse (dest r i) = -disp r i := by
  induction r generalizing i with
  | nil => simp [disp]
  | cons c r ih =>
    simp only [List.reverse_cons,disp_join,dest,Equiv.Perm.mul_apply,ih,dest_reverse,
      disp,inc_reverse];abel

end Dyson.Gas
