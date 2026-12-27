module
public import Dyson.Gas.Trace
public import Dyson.Core.Arc.Budget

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

def atTick : Tick L → Lift (Site L)
  | none => idle _
  | some a => Core.bond a

def roll (r : Story L) : Lift (Site L) := ⟨dest r,fun i => (disp r i).1⟩

@[simp] theorem roll_nil : roll ([] : Story L) = idle _ := rfl
@[simp] theorem roll_perm (r : Story L) : (roll r).perm = dest r := rfl
@[simp] theorem at_perm (c : Tick L) : (atTick c).perm = Gas.swap c := by cases c <;> rfl

theorem at_disp (c : Tick L) (i : Site L) : (atTick c).disp i = (inc c i).1 := by
  cases c with
  | none => rfl
  | some a =>
    have hh : (aim a.2).1 = axis a := by
      unfold axis
      generalize a.2 = j;fin_cases j <;> rfl
    simp only [atTick,Core.bond,inc,Prod.fst_sub]
    split_ifs <;> simp [hh]

theorem roll_front (c : Tick L) (r : Story L) :
    roll (c::r) = Core.follow (atTick c) (roll r) := by
  unfold roll Core.follow
  simp only [dest,disp,Prod.fst_add,at_disp,at_perm];rfl

theorem roll_join (r w : Story L) :
    roll (r++w) = Core.follow (roll r) (roll w) := by
  unfold roll Core.follow
  simp only [dest_join,disp_join,Prod.fst_add];rfl

def send (B : Finset (Site L)) (c : Tick L) := B.image (Gas.swap c)
def travel (B : Finset (Site L)) (r : Story L) := B.image (dest r)

@[simp] theorem travel_nil (B : Finset (Site L)) : travel B [] = B := by
  simp [travel,dest]

theorem travel_front (B : Finset (Site L)) (c : Tick L) (r : Story L) :
    travel B (c::r) = travel (send B c) r := by
  rw [travel,travel,send,image_image];rfl

theorem travel_join (B : Finset (Site L)) (r w : Story L) :
    travel B (r++w) = travel (travel B r) w := by
  rw [travel,travel,travel,image_image,dest_join];rfl

@[simp] theorem mem_travel : dest r i ∈ travel B r ↔ i ∈ B := by simp [travel]
@[simp] theorem mem_send : Gas.swap c i ∈ send B c ↔ i ∈ B := by simp [send]
@[simp] theorem send_nil (B : Finset (Site L)) : send B none = B := by simp [send,Gas.swap]

def Free (B : Finset (Site L)) (a : Edge L) := a.1 ∉ B ∧ tip a ∉ B
def seen (B : Finset (Site L)) : Tick L → Tick L
  | none => none
  | some a => if Free B a then none else some a
def record : Finset (Site L) → Story L → Story L
  | _,[] => []
  | B,c::r => seen B c :: record (send B c) r

theorem Free.fixAt (h : Free B a) (hi : i ∈ B) : Gas.swap (some a) i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun he => h.1 (he ▸ hi)) (fun he => h.2 (he ▸ hi))

theorem Free.send_eq (h : Free B a) : send B (some a) = B := by
  exact (image_congr (g:=id) (fun _ hi => h.fixAt hi)).trans image_id

@[simp] theorem send_seen (B : Finset (Site L)) (c : Tick L) : send B (seen B c) = send B c := by
  cases c with
  | none => rfl
  | some a => rw [seen];split
              next h => rw [send_nil,h.send_eq]
              rfl

theorem record_join (B : Finset (Site L)) (r w : Story L) :
    record B (r++w) = record B r ++ record (travel B r) w := by
  induction r generalizing B with
  | nil => simp [record]
  | cons c r ih => simp only [List.cons_append,record,ih,travel_front]

theorem recorded (r : Story L) (hi : i ∈ B) : dest (record B r) i = dest r i := by
  induction r generalizing B i with
  | nil => rfl
  | cons c r ih =>
    rw [record,dest,Equiv.Perm.mul_apply,dest,Equiv.Perm.mul_apply]
    suffices Gas.swap (seen B c) i = Gas.swap c i by rw [this];exact ih (mem_send.mpr hi)
    cases c with
    | none => rfl
    | some a => rw [seen];split
                next h => rw [h.fixAt hi];rfl
                rfl

@[simp] theorem travel_record (B : Finset (Site L)) (r : Story L) :
    travel B (record B r) = travel B r := image_congr fun _ hi => recorded r hi

end Dyson.Screen
