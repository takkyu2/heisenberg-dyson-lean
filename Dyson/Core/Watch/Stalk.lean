module
public import Dyson.Core.Watch.Marked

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

def mask (a : Root M) (t : Tag Prop) : Region := fun v => t M (a.shift v)

theorem limited (ht : Known φ t) (r : ℕ) (f : Region → α)
    (hf : ∀ S T : Region, (∀ v, near 0 v r → (S v ↔ T v)) → f S = f T) :
    Known φ (fun _ a => f (mask a t)) := by
  let g := fun (h : Cells r → Prop) v => if hv : v ∈ cube 0 r then h ⟨v,hv⟩ else False
  apply Known.of_eq ((together_tag (fun i : Cells r => ht.shift i.1)).comp (fun h => f (g h)))
  exact Eventually.of_forall fun M a => hf _ _ fun v hv => by
    simp only [g,dite_eq_left (mem_cube.mpr hv)];rfl

theorem scope (he : ∀ v, near 0 v (r+r+1) → S v → T v)
    (h : reaches S r 0) : reaches T r 0 := by
  obtain ⟨v,hv,hg⟩ := h
  obtain ⟨j,k,hj,hk,hs,hh⟩ := hv.initial (B:=box 0 (r+r)) (near_self _ _) hg
  have ht := he k (hj.last.2.trans hk.short) hs
  exact ⟨k,(hj.mono fun y h => he y (h.2.mono (by omega)) h.1).more hk ht,hh⟩

theorem local_reach (ht : Known φ t) (r : ℕ) :
    Known φ (fun _ a => reaches (mask a t) r 0) := by
  apply limited ht (r+r+1) (fun H => reaches H r 0)
  intro S T h
  exact propext ⟨scope (fun i hi => (h i hi).mp),scope (fun i hi => (h i hi).mpr)⟩

theorem travel (h : Walk S a v) (u : Point) : Walk (fun y => S (y-u)) (u+a) (u+v) := by
  induction h with
  | start h => exact .start (by simpa only [add_sub_cancel_left] using h)
  | more _ hh h ih => exact ih.more (hh.shift _) (by simpa only [add_sub_cancel_left] using h)

theorem transport (h : reaches S r a) (u : Point) (he : ∀ v, S (v-u) → T v) :
    reaches T r (u+a) := by
  obtain ⟨b,hb,hc⟩ := h
  refine ⟨_,(travel hb u).mono he,fun h => hc ?_⟩
  simpa using h.shift (-u)

def readAt (A : Site L → Prop) (i : Site L) : Region := fun v => A (locate i v)

theorem tall_eq (A : Site L → Prop) (i : Site L) (r : ℕ) :
    Tall A r i ↔ reaches (readAt A i) r 0 := by
  let x := Geometry.point i
  have hx : proj L x = i := proj_point _
  constructor
  · intro ht
    have hm : reaches (Tiles A) r x := Tall.at_lift (by rwa [hx])
    have hv := transport (T:=readAt A i) hm (-x) (fun v => by
      simp [Tiles,readAt,locate,hx,add_comm])
    rwa [neg_add_cancel] at hv
  intro ht
  refine ⟨x,hx,?_⟩
  simpa using transport (T:=Tiles A) ht x (fun v => by
    simp [Tiles,readAt,locate,hx])

theorem grows (ht : Tower A i j r) (hj : 0 < j) (hr : j ≤ r) (h : Tall A j i) :
    Tall A r i := by
  have h₀ : reaches (Tiles A) j (Geometry.point i) := Tall.at_lift (by rwa [proj_point])
  refine ⟨Geometry.point i,proj_point _,?_⟩
  induction r,hr using Nat.le_induction with
  | base => exact h₀
  | succ r hr ih =>
    exact Geometry.grow (by omega : 0<r) (by omega) (by omega : 5*r ≤ 20*r)
      (ht r hr (by omega)) (ih fun t ha hb => ht _ ha (by omega))

end Dyson.Core.Watch
