module
public import Dyson.Core.Probe.Plan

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

theorem read_part (W : Plan (n+1)) (e : Step M) (l : Seq M.Tape n) :
    read (part W (hop e)) (Traverse.path e l) = read W (begin e l) := by
  rcases e with ⟨a,y⟩
  change W (a.D y,route M n (a.arrive y,l)) M ((a.arrive y).shift (-a.D y)) =
    W (a.D y,route M n (a.arrive y,l)) M a
  rw [Root.arrive_eq,Root.shift_shift,add_neg_cancel,Root.shift_zero]

theorem head_eq (W : Plan (n+1)) (e : Step M) :
    pay (head W) e = draw M.Fresh n (fun l => read W (begin e l)) := by
  change start (part W (hop e)) M (e.1.shift (hop e)) = _
  rw [show e.1.shift (hop e) = toPt e from (e.1.arrive_eq e.2).symm]
  unfold start;apply congrArg (draw M.Fresh n).op
  funext l;exact read_part W e l

theorem start_cons (W : Plan (n+1)) : start W = samples ahead (head W) := by
  funext M a
  change M.Fresh (fun y => draw M.Fresh n fun l => read W (begin (a,y) l)) =
    M.Fresh (fun y => pay (head W) (a,y))
  simp only [head_eq]

theorem Bound.start (h : Bound W C) (a : Root M) :
    |Probe.start W M a| ≤ C :=
  ((draw M.Fresh n).abs_le _).trans ((draw M.Fresh n).le fun _ => h ..)

theorem Bound.part (h : Bound T C) (v : Point) : Bound (Probe.part T v) C :=
  fun _ _ _ => h ..

theorem Bound.head (h : Bound T C) : Bound (Probe.head T) C :=
  fun v _ _ => (h.part v).start _

theorem Bound.past (h : Bound T C) : Bound (Probe.past T) C := by
  intro l M a;apply Bound.avg;intro v M b;exact h ..

theorem Local.part (h : Local φ T) (v : Point) : Local φ (Probe.part T v) :=
  h.reindex (fun l => (v,l)) (fun _ => -v)

theorem Local.start (h : Local φ W) (H : Fine s φ) : Observable φ (Probe.start W) := by
  induction n with
  | zero => exact h.obs ()
  | succ n ih =>
    rw [start_cons]
    obtain ⟨C,hC,hc⟩ := h.bdd
    exact (forward H).observe (fun v => displaced (ih (h.part v)) v) hC hc.head

theorem Local.head (h : Local φ T) (H : Fine s φ) : Local φ (Probe.head T) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  exact ⟨fun v => displaced ((h.part v).start H) v,C,hC,hc.head⟩

theorem Local.past (h : Local φ T) (H : Fine s φ) : Local φ (Probe.past T) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  refine ⟨fun l => (backward H).observe ?_ hC ?_,C,hC,hc.past⟩
  · intro v;exact (h.part v).obs l
  intro v;exact hc.part v l

theorem Local.first (h : Local φ S) (n : ℕ) : Local φ (Probe.first S n) :=
  h.comp (fun l : Moves (n+1) => l.1)
theorem Local.tail (h : Local φ W) : Local φ (Probe.tail W) := h.reindex
  (fun l : Moves (n+1) => l.2) (fun l : Moves (n+1) => l.1)

theorem Local.settles [φ.NeBot] (h : Local φ W) (H : Fine s φ) (E : Empirical φ) :
    Settles φ fun M => Traverse.law M n (read W) := (h.start H).settles E

theorem past_eq (W : Plan (n+1)) (w : Path M n) :
    read (past W) w = M.Fresh (fun y => read W (begin (back w.1 y,y) w.2)) := by
  unfold read past samples
  apply congrArg M.Fresh.op
  funext y
  change W ((back w.1 y).D y,route M n w) M (w.1.shift (-behind M w.1 y)) =
    W ((back w.1 y).D y,route M n ((back w.1 y).arrive y,w.2)) M (back w.1 y)
  rw [← back_eq,arrive_back]

end Dyson.Core.Probe
