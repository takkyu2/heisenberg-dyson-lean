module
public import Dyson.Core.Limit.Signal

@[expose] public section
noncomputable section
namespace Dyson.Core.Limit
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
open Islands (free gauge paid current displacement slack)
open Journey (onHop signal entry price project Slope major)
open Extension (fourth)
open Tie (smooth remainder)
open Smooth (inc)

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
variable {Hc : ColdLimit s φ}

def Marked (φ : Filter Model) (D : Stream) :=
  ∃ S : Bet, (∀ v, Known φ (S v)) ∧ ∀ M, D M = pay S

variable {U₁ U₂ : Stream}

theorem Marked.cap (h : Marked φ U₁) (hC : 0 < C) :
    ∃ S : Bet, Local φ S ∧ Bound S C ∧ ∀ M e, Pointed.cap C (U₁ M e) = pay S e := by
  obtain ⟨S,hS,he⟩ := h
  let V : Bet := fun v M a => Pointed.cap C (S v M a)
  have hb : Bound V C := fun _ _ _ => cap_bound hC _
  exact ⟨V,⟨fun v => (Visible.choose (hS v) _ hC (cap_bound hC)).obs,_,hC,hb⟩,hb,
    fun M e => by rw [he];rfl⟩

theorem Marked.binary (h : Marked φ U₁) (k : Marked φ U₂) (f : ℝ → ℝ → ℝ) :
    Marked φ (fun M e => f (U₁ M e) (U₂ M e)) := by
  obtain ⟨S,hS,he⟩ := h;obtain ⟨T,hT,hh⟩ := k
  exact ⟨fun v M a => f (S v M a) (T v M a),fun v => (hS v).pair (hT v) f,
    fun M => by dsimp only;rw [he,hh];rfl⟩

theorem before (hA : Known φ A) : Marked φ (fun M e => A M e.1) :=
  ⟨fun _ => A,fun _ => hA,fun _ => rfl⟩

theorem after (hA : Known φ A) : Marked φ (fun M e => A M (toPt e)) := by
  refine ⟨fun v => Probe.trans v A,hA.shift,fun M => ?_⟩
  funext e;dsimp only;rw [step_eq];rfl

theorem dx_mark (φ : Filter Model) : Marked φ (fun _ => dx) := by
  let f (v : Point) := fun p : Prop => if p then (v 0:ℝ) else 0
  refine ⟨fun v M a => f v (Watch.vacant M a),fun v => (Watch.vacant_known φ).comp (f v),?_⟩
  intro M;funext e;by_cases h : e.1.i ∈ e.1.B <;> simp [pay,f,Watch.vacant,hop,dx,Root.dx_eq,h]

theorem gauge_known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Known (together hs) (fun _ => gauge m k 0) := by
  have hf : Known (together hs) (fun _ => Islands.free) := by
    have ht := (Watch.vacant_known (together hs)).comp (fun p : Prop => if p then (1:ℝ) else 0)
    exact ht.of_eq (Eventually.of_forall fun M a => by by_cases h : a.i ∈ a.B <;> simp [Islands.free,Watch.vacant,h])
  exact (Tie.known hs hc hw H).pair (hf.pair (Islands.offset_known hs hc hw H 0) (·*·))
    (fun p x => if p then x else 0)

theorem well_known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Known (together hs) (fun _ a => Ledger.one (Well m k a)) :=
  (Tie.known hs hc hw H).comp Ledger.one

theorem current_mark (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Marked (together hs) (fun _ => Islands.current m k 0) := by
  have hg := gauge_known hs hc hw H
  have hd := (dx_mark _).binary ((after hg).binary (before hg) (·-·)) (·+·)
  unfold Islands.current
  simp only [Islands.displacement_zero]
  exact hd

theorem Marked.hop (h : Marked φ U₁) (v : Point) :
    Marked φ (fun M => onHop v (U₁ M)) := by
  obtain ⟨S,hS,he⟩ := h
  refine ⟨fun w M a => if v=w then S w M a else 0,
    fun w => (hS w).comp (fun x => if v=w then x else 0),fun M => ?_⟩
  dsimp only;rw [he];rfl

theorem Marked.observable (h : Marked φ U₁) (H : Fine s φ)
    (hb : ∀ᶠ M in φ, M.flow (fun e => U₁ M e^8) ≤ X) :
    Observable φ (reduce U₁) := by
  apply Observable.close
  intro ε he
  obtain ⟨c,hc,hx⟩ := choose_cut 1 X he
  obtain ⟨S,hS,_,ht⟩ := h.cap hc
  refine ⟨_,hS.average H,?_⟩
  filter_upwards [hb] with M hm
  have h4 := cut_fourth M.flow (U₁ M) hc hm
  have hu := Journey.fourth_ineq M.flow (fun e => |U₁ M e - Pointed.cap c (U₁ M e)|)
  simp only [(by decide : Even 4).pow_abs] at hu
  have hi := hu.trans h4
  rw [one_mul] at hx
  apply lt_of_le_of_lt _ hx
  have hh : M.flow (fun e => |U₁ M e - Pointed.cap c (U₁ M e)|) ≤ √(√(X/c^4)) := by
    apply Real.le_sqrt_of_sq_le;apply Real.le_sqrt_of_sq_le
    rw [← pow_mul];exact hi
  rw [flow_eq] at hh
  apply le_trans _ hh
  apply M.pool.mono;intro a
  simp only [reduce,project,samples,ht]
  exact M.Fresh.difference _ _

end Dyson.Core.Limit
