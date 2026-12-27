module
public import Dyson.Core.Watch.Canopy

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
attribute [local irreducible] Geometry.ball Geometry.cube
variable {S T : Region} {A : Site L → Prop} {u : Point} {t : Tag Prop}
variable {limit : Model → ℕ}
open Ledger (one_nn)

theorem Known.bind {U : Tag α} (hU : Known φ U) (F : α → Tag β) (h : ∀ x, Known φ (F x)) :
    Known φ (fun M a => F (U M a) M a) := by
  apply Known.approx
  intro ε he
  obtain ⟨G,hg,ht⟩ := hU ε he
  let S := hg.finite.toFinset
  let get (u : Pattern) : S := ⟨G u,by simp [S]⟩
  have hc : Cyl get := by
    obtain ⟨D,T,hD⟩ := hg
    exact ⟨D,T,fun u v h k => Subtype.ext (hD u v h k)⟩
  refine ⟨_,(simple hc).pair (together_tag (fun i : S => h i.val)) (fun i f => f i),?_⟩
  filter_upwards [ht] with M hm
  refine lt_of_le_of_lt (M.pool.mono fun a => ?_) hm
  change Ledger.one (F (U M a) M a ≠ F (G (stamp a)) M a) ≤
    Ledger.one (U M a ≠ G (stamp a))
  unfold Ledger.one;split_ifs <;> grind

def vacant : Tag Prop := fun _ a => a.i ∉ a.B
theorem vacant_known (φ : Filter Model) : Known φ vacant :=
  ((simple (Pointed.mobile 0)).comp (· = true)).of_eq
    (Eventually.of_forall fun M a => by simp [liftTag,Pointed.stamp,vacant])

def hint : Tag Point := fun _ a => pick (mask a vacant) 60

def pointer (limit : Model → ℕ) (t : Tag Prop) : Tag Point :=
  fun M a => beacon limit t M a + hint M (a.shift (beacon limit t M a))

theorem pointer_known (ht : Known φ t) (hh : Heights φ limit t) :
    Known φ (pointer limit t) := by
  have H := chosen ht hh
  exact H.pair (H.bind (fun v M a => hint M (a.shift v))
    (fun v => (pick_known (vacant_known φ) 60).shift v)) (· + ·)

def imageAt (B : Finset (Site L)) (i : Site L) :=
  locate i (pick (readAt (fun j => j ∉ B) i) 60)

def pillar (A : Site L → Prop) (r : ℕ) (i : Site L) :=
  locate i (pick (readAt (Tall A r) i) (3*r))

def chosenSite (B : Finset (Site L)) (A : Site L → Prop) (r : ℕ) (i : Site L) :=
  imageAt B (pillar A r i)

theorem evaluates (t : Tag Prop) (limit : Model → ℕ) (a : Root M) :
    chosenSite a.B (land t a) (limit M) a.i = (a.shift (pointer limit t M a)).i := by
  rw [chosenSite,pillar,← beacon_eq]
  simp only [pointer,Root.shift,map_add,← add_assoc]
  rfl

end Dyson.Core.Watch
