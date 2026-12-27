module
public import Dyson.Core.Probe.Step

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

abbrev Moves := Seq Point
abbrev Plan (n : ℕ) := Moves n → Pointed.Field
abbrev Bet := Point → Pointed.Field

def route (M : Model) : (n : ℕ) → Path M n → Moves n
  | 0,_ => ()
  | n+1,(a,y,l) => (a.D y,route M n (a.arrive y,l))

def total : (n : ℕ) → Moves n → Point
  | 0,_ => 0
  | n+1,(v,t) => v + total n t

theorem total_route (w : Path M n) : total n (route M n w) = offset M n w := by
  induction n with
  | zero => rfl
  | succ n ih => rcases w with ⟨a,y,l⟩;simp only [route,total,ih,offset]

def read (W : Plan n) (w : Path M n) := W (route M n w) M w.1
def pay (B : Bet) (e : Step M) := B (hop e) M e.1

def Cond {α : Type} (φ : Filter Model) (W : α → Pointed.Field) :=
  ∀ l, Observable φ (W l)
def Bound {α : Type} (W : α → Pointed.Field) (C : ℝ) :=
  ∀ l M a, |W l M a| ≤ C

structure Local (φ : Filter Model) (W : α → Pointed.Field) : Prop where
  obs : Cond φ W
  bdd : ∃ C > 0, Bound W C

variable {U V : α → Pointed.Field} {W : Plan n} {S : Bet}
theorem Local.same (h : Observable φ A) (hC : 0 < C) (hb : ∀ M a, |A M a| ≤ C) :
    Local φ (fun _ : α => A) := ⟨fun _ => h,C,hC,fun _ => hb⟩

theorem Local.cyl (hJ : Cyl J) : Local φ (fun _ : α => fromPattern J) := by
  obtain ⟨C,hC,hb⟩ := hJ.bdd
  exact same hJ.observable hC fun _ _ => hb _

theorem Local.add (h : Local φ U) (g : Local φ V) :
    Local φ (fun l M a => U l M a + V l M a) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  obtain ⟨T,hT,ht⟩ := g.bdd
  exact ⟨fun l => plus (h.obs l) (g.obs l),C+T,by positivity,fun l M a =>
    (abs_add_le ..).trans (add_le_add (hc ..) (ht ..))⟩

theorem Local.sub (h : Local φ U) (g : Local φ V) :
    Local φ (fun l M a => U l M a - V l M a) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  obtain ⟨T,hT,ht⟩ := g.bdd
  exact ⟨fun l => minus (h.obs l) (g.obs l),C+T,by positivity,fun l M a =>
    (abs_sub ..).trans (add_le_add (hc ..) (ht ..))⟩

theorem Local.mul (h : Local φ U) (g : Local φ V) :
    Local φ (fun l M a => U l M a * V l M a) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  obtain ⟨T,hT,ht⟩ := g.bdd
  refine ⟨fun l => mult (h.obs l) (g.obs l) hC (hc l),C*T,by positivity,?_⟩
  intro l M a;rw [abs_mul];exact mul_le_mul (hc ..) (ht ..) (abs_nonneg _) hC.le

theorem Local.sq (h : Local φ U) : Local φ (fun l M a => (U l M a)^2) := by
  simp only [pow_two];exact h.mul h

theorem Local.reindex (h : Local φ U) (f : β → α) (v : β → Point) :
    Local φ (fun l => trans (v l) (U (f l))) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  exact ⟨fun l => displaced (h.obs _) _,C,hC,fun _ M a => hc _ M _⟩

theorem Local.comp (h : Local φ U) (f : β → α) :
    Local φ (fun l => U (f l)) := by
  obtain ⟨C,hC,hc⟩ := h.bdd
  exact ⟨fun l => h.obs _,C,hC,fun _ M a => hc _ M _⟩

theorem Local.clip (h : Local φ U) (hC : 0 < C) :
    Local φ (fun l M a => cap C (U l M a)) :=
  ⟨fun l => lips (h.obs l) _ one_pos (cap_lips _),C,hC,fun _ _ _ => cap_bound hC _⟩

theorem Local.fix (F : α → ℝ) (hC : 0 < C) (hf : ∀ v, |F v| ≤ C) :
    Local φ (fun v _ _ => F v) := ⟨fun v => (constant _).observable,C,hC,fun _ _ _ => hf _⟩

theorem Bound.read (h : Bound W C) (w : Path M n) : |Probe.read W w| ≤ C := h ..
theorem Bound.pay (h : Bound S C) (e : Step M) : |Probe.pay S e| ≤ C := h ..
theorem Bound.avg {D : Rand} (h : Bound S C) (a : Root M) :
    |samples D S M a| ≤ C :=
  (M.Fresh.abs_le _).trans (M.Fresh.le fun _ => h ..)

theorem Local.average (h : Local φ S) (H : Fine s φ) : Observable φ (samples ahead S) := by
  obtain ⟨C,hC,hc⟩ := h.bdd;exact (forward H).observe h.obs hC hc

def first (S : Bet) (n : ℕ) : Plan (n+1) := fun l => S l.1
def tail (W : Plan n) : Plan (n+1) := fun l => trans l.1 (W l.2)
def part (W : Plan (n+1)) (v : Point) : Plan n := fun l => trans (-v) (W (v,l))
def start (W : Plan n) : Pointed.Field :=
  fun M a => draw M.Fresh n fun l => read W (a,l)
def one (S : Bet) : Plan 1 := first S 0
def head (W : Plan (n+1)) : Bet := fun v => trans v (start (part W v))
def past (W : Plan (n+1)) : Plan n := fun l =>
  samples behind (fun v => part W v l)

@[simp] theorem read_first (S : Bet) (e : Step M) (l : Seq M.Tape n) :
    read (first S n) (begin e l) = pay S e := rfl
@[simp] theorem read_tail (W : Plan n) (e : Step M) (l : Seq M.Tape n) :
    read (tail W) (begin e l) = read W (Traverse.path e l) := by
  rcases e with ⟨a,y⟩
  change W (route M n (a.arrive y,l)) M (a.shift (a.D y)) =
    W (route M n (a.arrive y,l)) M (a.arrive y)
  rw [← Root.arrive_eq]

@[simp] theorem read_one (S : Bet) (w : Path M 1) :
    read (one S) w = pay S (w.1,w.2.1) := rfl

end Dyson.Core.Probe
