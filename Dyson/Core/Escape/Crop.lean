module
public import Dyson.Core.Escape.Ends

@[expose] public section
noncomputable section
namespace Dyson.Core.Escape
open Finset Matrix Function Filter Topology Real Dyson.Core.Pointed Dyson.Core.Geometry
open Shelves (schwarz schwarz_sq Booked)
open Extension (energy energy_nn)
open Dilute (Bracket)
open Traverse
open Probe
open TraceLimit
open Smooth (bracket UnitTest)
open Watch (Known Tag)
open Enclosure (Link Graph network edge origin neighbor)
open Extension (arrow)
open Tie
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (UnitTest)
open TraceLimit (pair)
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
variable {f g : Data} {δ : Contrast φ}
variable {τ : ℝ} {u : Point}
variable {e : Step M}

open Islands (free)
theorem end_free (x : Traverse.Path M n) : free (endAt M n x) = free x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a,y,l⟩
    change free (endAt M n (a.arrive y,l)) = free a
    rw [ih,Islands.free_jump]

theorem value_free (a : Root M) : value a * free a = value a := by
  rw [Islands.free];split
  next h => rw [mul_zero];exact (Refresh.F_zero M.hp M.hz _ h).symm
  rw [mul_one]

def restrict (W : Plan n) : Plan n := fun l M a => W l M a * free a

theorem restrict_local (h : Local φ W) : Local φ (restrict W) := h.mul (free_vis _).local

theorem restrict_paid (W : Plan n) : TraceLimit.pair (restrict W) = TraceLimit.pair W := by
  funext M
  rw [TraceLimit.pair_eq,TraceLimit.pair_eq]
  apply congrArg (Traverse.law M n).op;funext x
  change _ * (Probe.read W x * free x.1) = _
  rw [mul_left_comm,sub_mul,value_free,← end_free x,value_free];ring

def trim (B : Pointed.Field) (C : ℝ) (r : ℕ) (W : Plan n) : Plan n := fun l M a =>
  cap C (W l M a) * free a * Ledger.one (near 0 (Probe.total n l) r) *
    B M a * B M (a.shift (Probe.total n l))

theorem trim_eq (B : Pointed.Field) (C : ℝ) (r : ℕ) (W : Plan n) (x : Traverse.Path M n) :
    Probe.read (trim B C r W) x =
      cap C (Probe.read W x) * free x.1 * Ledger.one (near 0 (offset M n x) r) *
        B M x.1 * B M (endAt M n x) := by
  simp only [trim,Probe.read,total_route,end_eq]

theorem trim_range (B : Pointed.Field) (C : ℝ) (r : ℕ) (W : Plan n) :
    boundedRange (trim B C r W) r := by
  intro M x hx;simp [trim_eq,Ledger.one,hx]

theorem trim_local (hB : Visible φ B) (hC : 0 < C) (r : ℕ) (h : Local φ W) :
    Local φ (trim B C r W) := by
  have he := Local.fix (φ:=φ) (fun l : Moves n => Ledger.one (near 0 (Probe.total n l) r))
    one_pos (fun _ => by rw [abs_of_nonneg (Ledger.one_nn _)];exact Ledger.one_le _)
  have hd : Local φ (fun l : Moves n => Probe.trans (Probe.total n l) B) :=
    hB.local.reindex (fun _ => ()) (Probe.total n)
  exact ((((h.clip hC).mul (free_vis _).local).mul he).mul hB.local).mul hd

theorem trim_basic (hC : 0 < C) (x : ℝ) (a : Root M) (P : Prop) :
    |cap C x * free a * Ledger.one P| ≤ C := by
  rw [abs_mul,abs_mul,abs_of_nonneg (Ledger.one_nn _)]
  apply (mul_le_of_le_one_right (by positivity) (Ledger.one_le _)).trans
  apply (mul_le_of_le_one_right (by positivity) _).trans (cap_bound hC _)
  unfold Islands.free;split <;> simp

def Soft (B : Pointed.Field) := ∀ M a, B M a ∈ Set.Icc (0:ℝ) 1

theorem trim_bound (hB : Soft B) (hC : 0 < C) (r : ℕ) (W : Plan n) :
    Bound (trim B C r W) C := by
  intro l M a
  simp only [trim,abs_mul _ (B M _),abs_of_nonneg (hB _ _).1]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hB ..).1) (hB ..).2).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (hB ..).2).trans (trim_basic hC ..))

theorem trim_covered (hB : Soft B) (hC : 0 < C) (r : ℕ) (W : Plan n) :
    Covered (trim B C r W) B C := by
  intro M x
  rw [trim_eq,abs_mul,abs_mul,abs_of_nonneg (hB M x.1).1,
    abs_of_nonneg (hB M (endAt M n x)).1]
  exact ⟨(mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hB ..).1) (hB ..).2).trans
    (mul_le_mul_of_nonneg_right (trim_basic hC ..) (hB ..).1),
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (hB ..).2).trans
      (trim_basic hC ..)) (hB ..).1⟩

end Dyson.Core.Escape
