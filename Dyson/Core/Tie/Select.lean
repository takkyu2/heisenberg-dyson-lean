module
public import Dyson.Core.Tie.Present

@[expose] public section
noncomputable section
namespace Dyson.Core.Tie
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
open Shelves (Well Width)
open Enclosure (Spans)
open Smooth (inc)
variable {hc : Arch.Frozen m} {hw : Width s m k} {H : FieldLaw.Ordered s}

def smooth (m k : ℕ) : Pointed.Field := fun M => Extension.extend m k value
def remainder (m k : ℕ) : Pointed.Field := fun M a => value a - smooth m k M a
def active (m k : ℕ) : Tag Prop := fun _ a => Well m k a

theorem known (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) : Known (together hs) (active m k) := by
  intro ε he
  refine ⟨_,Pointed.constant True,?_⟩
  filter_upwards [Shelves.lost hs hc hw H (half_pos he)] with M hm
  apply lt_of_le_of_lt _ (half_lt_self he)
  simpa only [Watch.gap,active,Watch.liftTag,ne_eq,eq_iff_iff,iff_true] using hm.1

theorem home (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (hτ : 0 < τ) (N : ℕ) (v : Point) :
    Gate (together hs) (fun _ a => Spans m k N τ v a ∧ a.i ∉ a.B) (remainder m k) := by
  have hz : Known (together hs) (fun _ _ => (0:Point)) := by
    intro ε he;exact ⟨_,Pointed.constant (0:Point),Eventually.of_forall fun M => by
      simpa [Watch.gap,Watch.liftTag,Ledger.one] using he⟩
  have h := variable_gate (joint hs H) hτ N hz (Extension.arrow_known hs hc hw H)
  refine (h.neg.replace (active m k) (flag (known hs hc hw H) id) ?_).weaken ?_
  · intro M a ha
    have hu : Well m k a := ha
    simp [moveDiff,increment,remainder,smooth,Extension.extend,hu,Root.shift_zero,Extension.stop]
  rintro M a ⟨ha,hi⟩
  exact ⟨ha.well,near_self _ _,ha.start,ha.point hi⟩

theorem across (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (hτ : 0 < τ) (N : ℕ) (v : Point) :
    Gate (together hs) (fun _ a => Spans m k N τ v a) (inc v (smooth m k)) := by
  have hx := Extension.arrow_known hs hc hw H
  have h := variable_gate (joint hs H) hτ N hx ((hx.shift v).comp (v+·))
  refine (h.replace (active m k) (flag (known hs hc hw H) id) ?_).weaken ?_
  · intro M a ha
    have hu : Well m k a := ha
    have hy : Well m k (a.shift v) := hu
    simp [moveDiff,increment,Smooth.inc,Extension.diff,smooth,Extension.extend,hu,hy,
      Root.shift_shift,Extension.stop]
  intro M a ha
  exact ⟨ha.well,ha.start,ha.finish,ha.both⟩

theorem slope (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) :
    ∀ᶠ M in together hs, Journey.Slope (smooth m k M)
      (Extension.constant s m * √(fund s)) := by
  filter_upwards [Shelves.booked hs hc hw H,energy_bound (joint hs H)] with M hb he
  have hu := Journey.slope hb hc value
  have ht := Extension.constant_nn s m
  refine ⟨mul_nonneg ht (sqrt_nonneg _),fun v hv G => ?_⟩
  exact (hu.2 v hv G).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) ht) (Extension.fourth_nn ..))

theorem sublinear (hs : Bracket s m) (hc : Arch.Frozen m) (hw : Width s m k)
    (H : FieldLaw.Ordered s) (δ : Contrast (together hs)) :
    Smooth.Sublinear δ (smooth m k) :=
  Smooth.sublinear hs H δ (slope hs hc hw H)

end Dyson.Core.Tie
