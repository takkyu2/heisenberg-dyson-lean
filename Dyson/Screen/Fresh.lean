module
public import Dyson.Screen.Steps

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

def spare (B : Finset (Site L)) : Tick L → Tick L
  | none => none
  | some a => if Free B a then some a else none

def repl (B : Finset (Site L)) (c d : Tick L) : Tick L :=
  if seen B c = none then spare B d else c

@[simp] theorem spare_seen (B : Finset (Site L)) (c : Tick L) : seen B (spare B c) = none := by
  cases c with
  | none => rfl
  | some a => by_cases h : Free B a <;> simp [seen,spare,h]

@[simp] theorem seen_twice (B : Finset (Site L)) (c : Tick L) :
    seen B (seen B c) = seen B c := by
  cases c with
  | none => rfl
  | some a => by_cases h : Free B a <;> simp [seen,h]

theorem seen_ne (h : seen B c ≠ none) : seen B c = c := by
  cases c with
  | none => rfl
  | some a => unfold seen at *;split <;> simp_all

@[simp] theorem repl_seen (B : Finset (Site L)) (c d : Tick L) :
    repl B (seen B c) d = repl B c d := by
  rw [repl,repl,seen_twice]
  split
  · rfl
  exact seen_ne (by assumption)

@[simp] theorem seen_repl (B : Finset (Site L)) (c d : Tick L) :
    seen B (repl B c d) = seen B c := by
  rw [repl];split
  next h => rw [spare_seen,h]
  rfl

@[simp] theorem send_repl (B : Finset (Site L)) (c d : Tick L) :
    send B (repl B c d) = send B c := by
  rw [← send_seen B (repl B c d),seen_repl,send_seen]

def update : Finset (Site L) → Story L → Story L → Story L
  | B,c::r,d::w => repl B c d :: update (send B c) r w
  | _,_,_ => []

theorem update_record (B : Finset (Site L)) (r w : Story L) :
    update B (record B r) w = update B r w := by
  induction r generalizing B w with
  | nil => rfl
  | cons c r ih => cases w <;> simp [record,update,ih]

theorem record_update (B : Finset (Site L)) (h : r.length = w.length) :
    record B (update B r w) = record B r := by
  induction r generalizing B w with
  | nil => rfl
  | cons c r ih =>
    cases w with
    | nil => simp at h
    | cons d w => simp only [List.length_cons,Nat.succ.injEq] at h
                  simp [update,record,ih _ h]

theorem travel_update (B : Finset (Site L)) (h : r.length = w.length) :
    travel B (update B r w) = travel B r := by
  rw [← travel_record B (update ..),record_update _ h,travel_record]

theorem update_join (B : Finset (Site L)) (h : r.length = w.length) (u v : Story L) :
    update B (r++u) (w++v) = update B r w ++ update (travel B r) u v := by
  induction r generalizing B w with
  | nil => have hw := List.length_eq_zero_iff.mp h.symm;subst w;simp [update]
  | cons c r ih =>
    cases w with
    | nil => simp at h
    | cons d w => simp only [List.length_cons,Nat.succ.injEq] at h
                  simp only [List.cons_append,update,ih _ h,travel_front]

def sheet (μ : Mesh L) (B : Finset (Site L)) (r : Story L) : Aug (Site L) :=
  Matrix.of fun i j => μ.run r.length fun w => raw (roll (update B r w)) B i j

def layer (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) : Aug (Site L) :=
  Matrix.of fun i j => μ.atom fun e => raw (atTick (repl B c e)) B i j

@[simp] theorem sheet_record (μ : Mesh L) (B : Finset (Site L)) (r : Story L) :
    sheet μ B (record B r) = sheet μ B r := by
  have hr : (record B r).length = r.length := by
    induction r generalizing B <;> simp_all [record]
  simp only [sheet,hr,update_record]

@[simp] theorem sheet_nil (μ : Mesh L) (B : Finset (Site L)) :
    sheet μ B [] = raw (idle _) B := by ext;simp [sheet,update]

theorem same (μ : Mesh L) (n : ℕ) (he : ∀ r : Story L, r.length = n → F r = G r) :
    μ.run n F = μ.run n G :=
  le_antisymm (μ.compare n fun _ h => (he _ h).le) (μ.compare n fun _ h => (he _ h).ge)

theorem bar (ν : Avg α) (ρ : Avg β) (A : α → Aug (Site L)) (D : β → Aug (Site L))
    (i j : Ext (Site L)) :
    ν (fun a => ρ fun b => splice (A a) (D b) i j) =
      splice (Matrix.of fun p q => ν fun a => A a p q)
        (Matrix.of fun p q => ρ fun b => D b p q) i j := by
  simp only [splice_entry,Matrix.of_apply,Avg.add,Avg.sum,Avg.scale,Avg.mul]
  split_ifs <;> simp

theorem sheet_join (μ : Mesh L) (B : Finset (Site L)) (r w : Story L) :
    sheet μ B (r++w) = splice (sheet μ B r) (sheet μ (travel B r) w) := by
  ext i j
  rw [sheet,Matrix.of_apply,List.length_append,Mesh.join]
  refine Eq.trans ?_ (bar (μ.run r.length) (μ.run w.length) (fun p => raw (roll (update B r p)) B)
    (fun q => raw (roll (update (travel B r) w q)) (travel B r)) i j)
  apply same
  intro p hp
  apply same
  intro q _
  rw [update_join _ hp.symm,roll_join,raw_splice,show forward (roll (update B r p)) B =
    travel B r from travel_update B hp.symm]

theorem sheet_front (μ : Mesh L) (B : Finset (Site L)) (c : Tick L) (r : Story L) :
    sheet μ B (c::r) = splice (layer μ B c) (sheet μ (send B c) r) := by
  ext i j
  rw [sheet,Matrix.of_apply,List.length_cons,Mesh.front]
  refine Eq.trans ?_ (bar μ.atom (μ.run r.length) (fun e => raw (atTick (repl B c e)) B)
    (fun q => raw (roll (update (send B c) r q)) (send B c)) i j)
  congr 1; funext e;congr 1;funext q
  rw [update,roll_front,raw_splice,forward,at_perm,← send,send_repl]

end Dyson.Screen
