module
public import Dyson.Core.Bridge.Anchor

@[expose] public section
noncomputable section
namespace Dyson.Core.Bridge
open Finset Matrix Network Exposure HalfPlane Ports Sweeps Pass Pin Dyson.Core.Geometry
open scoped Classical

attribute [local irreducible] Dyson.Core.Geometry.ball
variable {L : ℕ} [NeZero L] {p z s : ℝ}
variable {B C : Finset (Site L)} {x y : Site L} {e : Edge L}
variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]
open Real
variable {d k n : ℕ} {b : ℝ} {l u : Strip L} {f : Site L → ℝ}
variable {a c v w : Point} {r j : ℕ}


def regionSet (L : ℕ) [NeZero L] (H : Region) :=
  univ.filter (fun y => ∃ v, H v ∧ proj L v = y)

theorem in_region {H : Region} : x ∈ regionSet L H ↔ ∃ v, H v ∧ proj L v = x := by
  simp [regionSet]

theorem surround {H : Region} (hr : 0 < r) (hw : NoWall c (20*r) H r)
    (hv : near c v (3*r)) (ht : reaches H r v)
    (hc : ¬Walk (Geometry.side c (20*r) H) v c) :
    ∃ F : Finset (Site L), proj L c ∈ F ∧ F ⊆ ball (proj L c) (2*r) ∧
      Border F (regionSet L (Walk (Geometry.side c (20*r) H) v)) := by
  let P := Walk (Geometry.side c (20*r) H) v
  let Q := Walk (Geometry.side c (20*r) (opp P)) c
  have hq : Q c := .start ⟨near_self _ _,hc⟩
  have hi (u) (hu : Q u) : near c u (2*r) := by
    by_contra hn
    have hl : long Q r := long.pair hq hu (by rwa [← two_mul])
    obtain ⟨j,hj,hm⟩ := join_set (by omega : r < 20*r) hw
      (A := Geometry.side c (20*r) H)
      (fun _ h => h.1) (fun _ h g => ⟨h,g⟩) (x := v) ⟨hv.mono (by omega),ht.opened⟩
      (ht.long_inside hv (by omega)) (component_connected _ c)
      (fun _ h => h.last.1) hl
    exact hj.last.2 hm
  refine ⟨regionSet L Q,in_region.mpr ⟨c,hq,rfl⟩,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi',rfl⟩ := in_region.mp hj
    exact project_near _ (hi i hi')
  intro i hi' j hj
  obtain ⟨u,hu,rfl⟩ := in_region.mp hi'
  rcases adj_lift hj with rfl|⟨w,he,rfl⟩
  · exact Or.inl (in_region.mpr ⟨u,hu,rfl⟩)
  by_cases hw : P w
  · exact Or.inr (in_region.mpr ⟨w,hw,rfl⟩)
  exact Or.inl (in_region.mpr ⟨w,hu.more he ⟨((hi _ hu).trans he.short).mono (by omega),hw⟩,rfl⟩)

theorem Tower.enclose {A : Site L → Prop} (ht : Tower A x r r) (hr : 0 < r) :
    ∃ D : Finset (Site L),
      (x ∈ D ∨ ∃ F, x ∈ F ∧ F ⊆ ball x (2*r) ∧ Border F D) ∧
      ∀ i ∈ D, ∃ v w, proj L v = anchor A r x ∧ proj L w = i ∧
        Walk (Geometry.side (Geometry.point x) (20*r) (Tiles A)) v w := by
  obtain ⟨i,hi,hs⟩ := ht.lift hr le_rfl
  obtain ⟨hx,hv⟩ := anchor_min hs hi
  obtain ⟨v,h1,h2⟩ := lift_in (c := Geometry.point x) (by rw [proj_point]; exact hx :
    Near (proj L (Geometry.point x)) (anchor A r x) (3*r))
  rw [← h2] at hv
  let P := Walk (Geometry.side (Geometry.point x) (20*r) (Tiles A)) v
  refine ⟨regionSet L P,?_,?_⟩
  · by_cases hc : P (Geometry.point x)
    · exact .inl (in_region.mpr ⟨_,hc,proj_point x⟩)
    right
    simpa only [proj_point] using surround (L := L) hr (ht r le_rfl le_rfl) h1 hv.at_lift hc
  intro j hj
  obtain ⟨w,hw,hj'⟩ := in_region.mp hj
  exact ⟨v,w,h2,hj',hw⟩

end Dyson.Core.Bridge
