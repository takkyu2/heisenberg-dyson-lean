module
public import Dyson.Core.Watch.Recorder

@[expose] public section
noncomputable section
namespace Dyson.Core.Watch
open Finset Matrix Function Filter Topology Refresh Reach Bins Located OrbitLaw Process Dyson.Core.Geometry
open Real (exp exp_pos)
open Dyson.Core.Pointed Bridge Sweeps Network Layer
open scoped Classical

set_option linter.unusedSectionVars false
variable {α β ι I : Type} [Fintype ι] [DecidableEq ι]
variable {L n k m q j r R d : ℕ} [NeZero L] [NeZero k] {s p h ε C : ℝ} {l : Filter I}
variable {M : Model} {φ : Filter Model}
variable {i : Site L} {a v : Point} {X : List (Mark (Edge L))} {Y : List (Mark (Window R))}
variable {e : Edge L} {g : Edge L × Bool} {x y : Page L n}
attribute [local irreducible] Geometry.ball
open Ledger (one one_nn)
variable {γ : Type}

abbrev Tag (α : Type) := (M : Model) → Root M → α

def liftTag (F : Pattern → α) : Tag α := fun _ v => F (stamp v)
def gap (X Y : Tag α) (M : Model) := M.pool fun a => Ledger.one (X M a ≠ Y M a)
def Known (φ : Filter Model) (X : Tag α) :=
  ∀ ε > 0, ∃ F : Pattern → α, Cyl F ∧ ∀ᶠ M in φ, gap X (liftTag F) M < ε

variable {U V : Tag α} {W : Tag β}

theorem combine_error (h : ∀ᶠ M in φ, gap U V M < ε/2)
    {Y : Tag α} (h' : ∀ᶠ M in φ, gap V Y M < ε/2) : ∀ᶠ M in φ, gap U Y M < ε := by
  filter_upwards [h,h'] with M hm hn
  refine lt_of_le_of_lt ?_ ((add_lt_add hm hn).trans_eq (add_halves _))
  rw [gap,gap,gap,← Avg.add]
  exact M.pool.mono fun a => by unfold Ledger.one;split_ifs <;> first | linarith | grind

theorem Known.approx (h : ∀ ε > 0, ∃ V, Known φ V ∧ ∀ᶠ M in φ, gap U V M < ε) :
    Known φ U := by
  intro ε he
  obtain ⟨V,hv,hj⟩ := h (ε/2) (half_pos he)
  obtain ⟨F,hf,ht⟩ := hv (ε/2) (half_pos he)
  exact ⟨F,hf,combine_error hj ht⟩

theorem Known.of_eq (hf : Known φ U) (h : ∀ᶠ M in φ, ∀ a, U M a = V M a) : Known φ V :=
  fun ε he => by
    obtain ⟨F,hg,ht⟩ := hf ε he
    refine ⟨F,hg,?_⟩
    filter_upwards [h,ht] with M hm hj
    simpa only [gap,← hm] using hj

theorem simple {F : Pattern → α} (hf : Cyl F) : Known φ (liftTag F) :=
  fun _ he => ⟨F,hf,Eventually.of_forall fun _ => by simpa [gap,Ledger.one] using he⟩

theorem Known.shift (hf : Known φ U) (v : Point) : Known φ (fun M a => U M (a.shift v)) := by
  intro ε he
  obtain ⟨F,hg,ht⟩ := hf ε he
  refine ⟨_,hg.shift v,?_⟩
  filter_upwards [ht] with M hm
  rw [gap,← pool_shift _ v] at hm
  simpa only [gap,liftTag,stamp_shift] using hm

theorem Known.comp (hf : Known φ U) (f : α → β) : Known φ (fun M a => f (U M a)) := by
  intro ε he
  obtain ⟨F,hg,ht⟩ := hf ε he
  refine ⟨_,hg.comp f,?_⟩
  filter_upwards [ht] with M hm
  refine lt_of_le_of_lt (M.pool.mono fun a => ?_) hm
  unfold Ledger.one liftTag
  split_ifs <;> grind

theorem Known.pair (hf : Known φ U) (hg : Known φ W) (f : α → β → γ) :
    Known φ (fun M a => f (U M a) (W M a)) := by
  intro ε he
  obtain ⟨F,hF,ht⟩ := hf (ε/2) (half_pos he)
  obtain ⟨G,hG,hu⟩ := hg (ε/2) (half_pos he)
  refine ⟨_,hF.pair hG f,?_⟩
  filter_upwards [ht,hu] with M hm hn
  refine lt_of_le_of_lt ?_ ((add_lt_add hm hn).trans_eq (add_halves _))
  rw [gap,gap,gap,← Avg.add]
  refine M.pool.mono fun a => ?_
  unfold Ledger.one liftTag
  split_ifs <;> grind

end Dyson.Core.Watch
