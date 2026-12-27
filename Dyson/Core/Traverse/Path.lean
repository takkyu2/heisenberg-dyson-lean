module
public import Dyson.Core.Dyadic.Estimate

@[expose] public section
noncomputable section
namespace Dyson.Core.Traverse
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball Geometry.cube
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k j m q R r d : ℕ} [NeZero L] {s h p z ε C : ℝ}
variable {t : Fin 3}
variable {M : Model} {φ : Filter Model} {a : Root M}
variable {v w b : Point} {N : ℕ}
variable {F G : Root M → ℝ} {X Y : ℝ}
variable {hs : Bracket s m}
variable {D H : Step M → ℝ}

def Seq (α : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => α × Seq α n

def single (x : α) : Avg α where
  op := LinearMap.proj x
  increasing h := h x
  normalized _ := rfl

def draw (μ : Avg α) : (n : ℕ) → Avg (Seq α n)
  | 0 => single ()
  | n+1 => μ.bind (fun _ => draw μ n)

abbrev Path (M : Model) (n : ℕ) := Root M × Seq M.Tape n

def law (M : Model) (n : ℕ) : Avg (Path M n) :=
  M.pool.bind fun _ => draw M.Fresh n

def path (e : Step M) (l : Seq M.Tape n) : Path M n := (toPt e,l)

def begin (e : Step M) (l : Seq M.Tape n) : Path M (n+1) := (e.1,(e.2,l))

def endAt (M : Model) : (n : ℕ) → Path M n → Root M
  | 0, w => w.1
  | n+1, (a,y,l) => endAt M n (a.arrive y,l)

def offset (M : Model) : (n : ℕ) → Path M n → Point
  | 0,_ => 0
  | n+1,(a,y,l) => a.D y + offset M n (a.arrive y,l)

def addUp (D : Step M → ℝ) : (n : ℕ) → Path M n → ℝ
  | 0,_ => 0
  | n+1,(a,y,l) => D (a,y) + addUp D n (a.arrive y,l)

theorem law_eq (G : Path M n → ℝ) :
    law M n G = M.pool fun a => draw M.Fresh n fun l => G (a,l) := rfl

theorem law_succ (G : Path M (n+1) → ℝ) :
    law M (n+1) G = M.flow fun e => draw M.Fresh n fun l => G (begin e l) := rfl

theorem law_split (G : Path M n → ℝ) :
    M.flow (fun e => draw M.Fresh n fun l => G (path e l)) = law M n G :=
  flow_end (fun a => draw M.Fresh n fun l => G (a,l))

theorem at_start (n : ℕ) (F : Root M → ℝ) :
    law M n (fun w => F w.1) = M.pool F := by simp only [law_eq,Avg.const]

@[simp] theorem end_cons (e : Step M) (l : Seq M.Tape n) :
    endAt M _ (begin e l) = endAt M n (path e l) := rfl

@[simp] theorem add_cons (D : Step M → ℝ) (e : Step M) (l : Seq M.Tape n) :
    addUp D _ (begin e l) = D e + addUp D n (path e l) := rfl

@[simp] theorem offset_cons (e : Step M) (l : Seq M.Tape n) :
    offset M _ (begin e l) = hop e + offset M n (path e l) := rfl

theorem at_end (n : ℕ) (F : Root M → ℝ) :
    law M n (fun w => F (endAt M n w)) = M.pool F := by
  induction n with
  | zero => exact at_start _ F
  | succ n ih =>
    rw [law_succ,← ih]
    exact law_split (fun w => F (endAt M n w))

theorem end_eq (w : Path M n) : endAt M n w = w.1.shift (offset M n w) := by
  induction n with
  | zero => exact (Root.shift_zero _).symm
  | succ n ih =>
    rcases w with ⟨a,y,l⟩
    change endAt M n (a.arrive y,l) = a.shift (a.D y + offset M n (a.arrive y,l))
    rw [ih,← Root.shift_shift,← Root.arrive_eq]

theorem exact_grad (F : Root M → ℝ) (w : Path M n) :
    addUp (grad F) n w = F (endAt M n w)-F w.1 := by
  induction n with
  | zero => change (0:ℝ) = F w.1-F w.1; ring
  | succ n ih =>
    rcases w with ⟨a,y,l⟩
    change grad F (a,y) + addUp (grad F) n (a.arrive y,l) = F (endAt M n (a.arrive y,l))-F a
    rw [ih]
    simp [grad,toPt,fromPt]

end Dyson.Core.Traverse
