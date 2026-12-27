module
public import Dyson.Core.Probe.Project

@[expose] public section
noncomputable section
namespace Dyson.Core.Probe
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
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
variable {A B : Pointed.Field} {J : Pattern → ℝ}
variable {U V : α → Pointed.Field} {W : Plan n} {T : Plan (n+1)} {S : Bet}

def before (w : Path M n) (y : M.Tape) := begin (back w.1 y,y) w.2

theorem rev_law (G : Path M (n+1) → ℝ) :
    Traverse.law M (n+1) G = Traverse.law M n fun w => M.Fresh fun y => G (before w y) := by
  rw [law_succ,← flow_rev,flow_eq,law_eq]
  apply congrArg M.pool.op;funext a
  have hf (g : M.Tape → ℝ) : M.Fresh g =
      ∑ y, Switches.prior (fun _ => M.p) y * g y := rfl
  simp only [before,hf,Avg.sum,Avg.scale]

theorem past_prod (W : Plan (n+1)) (G : Path M n → ℝ) :
    M.flow (fun e => draw M.Fresh n fun l => G (Traverse.path e l) * read W (begin e l)) =
    Traverse.law M n fun w => G w * read (past W) w := by
  let K (u : Path M (n+1)) := G (u.1.arrive u.2.1,u.2.2) * read W u
  change Traverse.law M (n+1) K = _
  rw [rev_law]
  simp only [K,before,begin,arrive_back,Avg.scale,past_eq]

def price (W : Plan n) (M : Model) := Traverse.law M n fun w => read W w ^ 2
def fee (S : Bet) (M : Model) := M.flow (fun e => pay S e ^ 2)

theorem past_le (W : Plan (n+1)) (M : Model) : price (past W) M ≤ price W M := by
  unfold price
  rw [rev_law]
  refine (Traverse.law M n).mono fun w => ?_
  rw [past_eq]
  exact M.Fresh.square (fun y => read W (before w y))

def rem (W : Plan (n+1)) : Plan (n+1) :=
  fun l M a => W l M a - first (head W) n l M a

theorem Local.rem (h : Local φ T) (H : Fine s φ) :
    Local φ (Probe.rem T) := h.sub ((h.head H).first n)

@[simp] theorem read_rem (W : Plan (n+1)) (e : Step M) (l : Seq M.Tape n) :
    read (rem W) (begin e l) = read W (begin e l) - pay (head W) e := rfl

theorem variance (μ : Avg α) (f : α → ℝ) :
    μ (fun x => (f x - μ f)^2) = μ (fun x => f x^2) - (μ f)^2 := by
  simp only [sub_sq, Avg.add,Avg.sub,Avg.mul,Avg.scale,Avg.const];ring

theorem decomp (W : Plan (n+1)) (M : Model) :
    fee (head W) M + price (past (rem W)) M ≤ price W M := by
  apply (add_le_add le_rfl (past_le (rem W) M)).trans
  simp only [price,fee,law_succ,read_rem,head_eq,variance,Avg.sub]
  exact le_of_eq (by ring)

def rewind : (n : ℕ) → Plan n → Pointed.Field
  | 0,W => W ()
  | n+1,W => rewind n (past W)

theorem Local.rewind (h : Local φ W) (H : Fine s φ) : Observable φ (Probe.rewind n W) := by
  induction n with
  | zero => exact h.obs ()
  | succ n ih => exact ih (h.past H)

theorem Bound.rewind (h : Bound W C) (a : Root M) : |Probe.rewind n W M a| ≤ C := by
  induction n with
  | zero => exact h ..
  | succ n ih => exact ih h.past

theorem end_prod (F : Root M → ℝ) (W : Plan n) :
    Traverse.law M n (fun w => F (endAt M n w) * read W w) =
    M.pool (fun a => F a * rewind n W M a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [law_succ,rewind,← ih]
    exact past_prod W (fun w => F (endAt M n w))

theorem start_prod (F : Root M → ℝ) (W : Plan n) :
    Traverse.law M n (fun w => F w.1 * read W w) =
    M.pool (fun a => F a * start W M a) := by
  simp only [law_eq,Avg.scale,start]

theorem Local.price [φ.NeBot] (h : Local φ W) (H : Fine s φ) (E : Empirical φ) :
    Settles φ (Probe.price W) := h.sq.settles H E

theorem Local.fee [φ.NeBot] (h : Local φ S) (H : Fine s φ) (E : Empirical φ) :
    Settles φ (Probe.fee S) := (h.first 0).price H E

end Dyson.Core.Probe
