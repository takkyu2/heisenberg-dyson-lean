module
public import Dyson.Core.Pointed.Average

@[expose] public section
noncomputable section
namespace Dyson.Core.Pointed
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]

structure Model where
  j : ℕ
  n : ℕ
  p : ℝ
  h : ℝ
  nonempty : n ≠ 0
  fine : res j ∣ n
  small : 120*p ≤ 1
  pos : 0 ≤ p
  field : 0 < h

namespace Model

abbrev L (M : Model) := side M.j
abbrev q (M : Model) := res M.j
abbrev Grid (M : Model) := Site M.L
abbrev Tape (M : Model) := Page M.L M.n
instance (M : Model) : NeZero M.n := ⟨M.nonempty⟩

variable (M : Model)
theorem hL : 3 ≤ M.L := le_trans (by decide) (side_ge _)
theorem hp : M.p ∈ Set.Icc (0:ℝ) 1 := ⟨M.pos,by linarith [M.small]⟩
def z := exp (-M.h)
theorem hz : M.z ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr M.field)⟩
def temp := M.p*M.n
def V := (M.L:ℝ)^3
theorem Vpos : 0 < M.V := volume_pos _
theorem card : (Fintype.card M.Grid:ℝ) = M.V := by rw [volume,Nat.cast_pow];rfl
def Fresh : Avg M.Tape where
  op := dice M.p
  increasing := dice_mono M.hp
  normalized := dice_const _

end Model

structure Root (M : Model) where
  x : M.Tape
  i : M.Grid
  B : Finset M.Grid
  closed : Revelation.Closed (play (logbook x)) B

variable {M : Model}

def atRoot (x : M.Tape) (i : M.Grid) (B : Finset M.Grid) : Root M :=
  if hc : Revelation.Closed (play (logbook x)) B then ⟨x,i,B,hc⟩
  else ⟨x,i,∅,by simp [Revelation.Closed]⟩

@[simp] theorem atRoot_eq {x : M.Tape} {B : Finset M.Grid}
    (hc : Revelation.Closed (play (logbook x)) B) (i : M.Grid) :
    atRoot (M:=M) x i B = ⟨x,i,B,hc⟩ := by rw [atRoot,dite_eq_left hc]

def Root.shift (r : Root M) (v : Point) : Root M := {r with i:=r.i + proj M.L v}
def Root.D (r : Root M) (y : M.Tape) := Reach.D r.x r.B r.i y
def Root.dx (r : Root M) (y : M.Tape) := Refresh.delta r.x r.B r.i y
def Root.arrive (r : Root M) (y : M.Tape) : Root M := {r with i:=jump r.x r.B y r.i}

theorem Root.arrive_eq (r : Root M) (y : M.Tape) : r.arrive y = r.shift (r.D y) := by
  simp only [arrive,Root.shift,Root.D,dest M.hL]

theorem Root.shift_shift (r : Root M) (v w : Point) : (r.shift v).shift w = r.shift (v+w) := by
  simp [Root.shift,add_assoc]

theorem Root.shift_zero (r : Root M) : r.shift 0 = r := by simp [Root.shift]

theorem Root.dx_eq (r : Root M) (y : M.Tape) : r.dx y =
    if r.i ∈ r.B then 0 else (r.D y 0 : ℝ) := primary ..

end Dyson.Core.Pointed
