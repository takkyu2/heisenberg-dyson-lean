module
public import Dyson.Core.Tie.Silent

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

def boundedRange (W : Plan n) (r : ℕ) :=
  ∀ (M : Model) (x : Path M n), ¬near 0 (offset M n x) r → Probe.read W x = 0

def seek (W : Plan n) (R : ℕ) (v : Point) : Plan n := fun l M a =>
  Ledger.one (total n l+v ∈ cube 0 R)*W l M a

theorem seek_local (h : Local φ W) (R : ℕ) (v : Point) : Local φ (seek W R v) :=
  (Local.fix (fun l : Moves n => Ledger.one (total n l+v ∈ cube 0 R))
    one_pos (fun _ => by rw [abs_of_nonneg (Ledger.one_nn _)];exact Ledger.one_le _)).mul h

theorem seek_bound (h : Bound W C) (R : ℕ) (v : Point) : Bound (seek W R v) C := by
  intro l M a
  rw [seek,abs_mul,abs_of_nonneg (Ledger.one_nn _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Ledger.one_le _)).trans (h l M a)

theorem seek_eq (W : Plan n) (R : ℕ) (v : Point) (x : Path M n) :
    Probe.read (seek W R v) x =
    Ledger.one (offset M n x+v ∈ cube 0 R)*Probe.read W x := by
  simp only [Probe.read,seek,total_route]

theorem cube_change (hv : near 0 v r) (f : Point → ℝ) (R : ℕ) :
    ∑ b ∈ cube 0 (R+r), Ledger.one (v+b ∈ cube 0 R) * f b =
    ∑ u ∈ cube 0 R, f (u-v) := by
  simp only [Ledger.one,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij' (fun b _ => v+b) (fun u _ => u-v)
  · intro b hb;exact (mem_filter.mp hb).2
  · intro u hu
    refine mem_filter.mpr ⟨mem_cube.mpr ?_,by simpa using hu⟩
    have hh := mem_cube.mp hu
    intro i
    have hv' := hv i;have hu' := hh i
    simp only [Pi.zero_apply,Pi.sub_apply,Nat.cast_add] at *;omega
  · intro b _;abel
  · intro u _;abel
  intro b _;simp

theorem relocate (h : boundedRange W r) (R : ℕ) (x : Path M n) (F : Root M → ℝ) :
    vol R * ((F (endAt M n x) - F x.1)*Probe.read W x) =
    (∑ v ∈ cube 0 R, Extension.diff v F x.1*Probe.read W x) -
    ∑ v ∈ cube 0 (R+r), Extension.diff v F (endAt M n x) * Probe.read (seek W R v) x := by
  simp only [seek_eq]
  by_cases hv : near 0 (offset M n x) r
  · have hh (v : Point) :
        Extension.diff v F (endAt M n x) *
          (Ledger.one (offset M n x+v ∈ cube 0 R)*Probe.read W x) =
        Ledger.one (offset M n x+v ∈ cube 0 R) *
          (Extension.diff v F (endAt M n x)*Probe.read W x) := by ring
    simp only [hh]
    rw [cube_change hv (fun v => Extension.diff v F (endAt M n x)*Probe.read W x),
      ← sum_sub_distrib]
    conv => lhs;rw [← card_real (0:Point) R,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl;intro i _
    simp only [Extension.diff,end_eq,Root.shift_shift,add_sub_cancel];ring
  simp [h M x hv]

end Dyson.Core.Escape
