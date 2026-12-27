module
public import Dyson.Core.Watch.Scout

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

def sparse (u : Pattern) : Prop := ((cube 0 41).filter (fun i => u.2 i = false)).card < 6

theorem bounded : Cyl sparse := by
  refine ⟨∅,cube 0 41,fun u v _ h => ?_⟩
  unfold sparse
  rw [filter_congr (s:=cube 0 41) (p:=fun i => u.2 i = false) (q:=fun i => v.2 i = false)
    (fun i hi => by rw [h i hi])]

theorem thin_size (B : Finset (Site L)) (i : Site L) :
    Thin B i ↔ ((Geometry.ball i 41).filter (· ∈ B)).card < 6 := by
  rw [Thin,← not_le]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨S,hS,hB⟩
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
    rw [← he]
    exact card_le_card fun j hj => mem_filter.mpr ⟨hs hj,hB hj⟩
  intro hc
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hc
  exact ⟨S,mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _),hc⟩,fun j hj =>
    (mem_filter.mp (hS hj)).2⟩

theorem tied (hL : 2*41<M.L) (a : Root M) : sparse (stamp a) ↔ Thin a.B a.i := by
  rw [sparse,thin_size,Geometry.ball,filter_image]
  have hi : Set.InjOn (fun v => a.i + proj M.L v) ↑(cube 0 41) := by
    intro x hx y hy he
    exact proj_inj hL _ hx hy (add_left_cancel he)
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr (filter_subset _ _)))]
  simp [Pointed.stamp]

theorem thin_known (H : Pointed.Fine s φ) : Known φ (fun _ a => Thin a.B a.i) := by
  apply Known.of_eq (simple bounded)
  filter_upwards [H.side.eventually (eventually_gt_atTop (2*41))] with M hl a
  exact propext (tied hl a)

def openAt (k d : ℕ) (M : Model) (a : Root M) :=
  Safe a.B 0 d (headAt (M.n/k) (logbook a.x)) (suffix (M.n/k) (logbook a.x)) a.i

theorem open_known (H : Pointed.Fine s φ) (k d : ℕ) [NeZero k] : Known φ (openAt k d) := by
  have ha := (thin_known H).pair ((early_known H k).pair (calm H d) And) And
  have hu := together_tag (fun i : Cells (4*d) => ha.shift i.1)
  apply Known.of_eq (hu.comp (fun f => ∀ i, f i))
  exact Eventually.of_forall fun M a => by
    apply propext
    simp only [openAt,Safe,Bridge.Fine,headAt,suffix,List.take_append_drop,Root.shift]
    refine ⟨fun h y hy => ?_,fun h i =>
      h _ (near_iff.mpr ⟨_,mem_cube.mp i.2,rfl⟩)⟩
    obtain ⟨v,hv,rfl⟩ := near_iff.mp hy
    exact h ⟨v,mem_cube.mpr hv⟩

end Dyson.Core.Watch
