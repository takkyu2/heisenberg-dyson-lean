module
public import Dyson.Core.Bridge.Clear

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


def Tiles (A : Site L → Prop) : Region := fun i => A (proj L i)
def Tower (A : Site L → Prop) (x : Site L) (j r : ℕ) :=
  ∀ t, j ≤ t → t ≤ r → NoWall (Geometry.point x) (20*t) (Tiles A) t

def Tall (A : Site L → Prop) (r : ℕ) (x : Site L) :=
  ∃ i, proj L i = x ∧ reaches (Tiles A) r i

def pillars (A : Site L → Prop) (r : ℕ) := univ.filter (Tall A r)

def anchor (A : Site L → Prop) (r : ℕ) (x : Site L) :=
  if h : (pillars A r).Nonempty then
    Classical.choose (exists_min_image (pillars A r) (steps x) h) else x

variable {A : Site L → Prop}

theorem shift_walk {u : Point} (hu : proj L u = 0) (h : Walk (Tiles A) a v) :
    Walk (Tiles A) (u+a) (u+v) := by
  induction h with
  | start ha => exact .start (by simpa [Tiles,hu] using ha)
  | more _ e hi ih => exact ih.more (e.shift u) (by simpa [Tiles,hu] using hi)

theorem Tall.at_lift (h : Tall A r (proj L a)) : reaches (Tiles A) r a := by
  obtain ⟨u,hu,v,hv,hn⟩ := h
  let t := a-u
  have ht : proj L t = 0 := by simp [t,hu]
  have he : t+u = a := sub_add_cancel _ _
  have hw := shift_walk ht hv
  rw [he] at hw
  refine ⟨_,hw,fun hm => hn ?_⟩
  rw [← he] at hm
  simpa only [neg_add_cancel_left] using hm.shift (-t)

theorem Tower.lift (ht : Tower A x j r) (hj : 0 < j) (hr : j ≤ r) :
    ∃ y, Near x y (3*j) ∧ Tall A r y := by
  obtain ⟨i,hi,hs⟩ := Geometry.crossing hj ((ht j le_rfl hr).smaller (by omega))
  have hu (t) (hjt : j ≤ t) (htr : t ≤ r) : reaches (Tiles A) t i := by
    induction t, hjt using Nat.le_induction with
    | base => exact hs
    | succ t hjt ih =>
      exact Geometry.grow (by omega : 0 < t) (by omega) le_rfl
        ((ht t hjt (by omega)).restrict hi (by omega)) (ih (by omega))
  exact ⟨proj L i,by simpa using project_near L hi,i,rfl,hu r hr le_rfl⟩

theorem anchor_min (ht : Tall A r y) (hn : Near x y j) :
    Near x (anchor A r x) j ∧ Tall A r (anchor A r x) := by
  have hy : y ∈ pillars A r := mem_filter.mpr ⟨mem_univ _,ht⟩
  have hh : (pillars A r).Nonempty := ⟨y,hy⟩
  have hs := exists_min_image (pillars A r) (steps x) hh
  rw [anchor,dite_eq_left hh]
  obtain ⟨hm,he⟩ := Classical.choose_spec hs
  exact ⟨(within _ _).mono ((he y hy).trans (steps_le hn)),(mem_filter.mp hm).2⟩

theorem Tower.anchor_path (ht : Tower A x j r) (hj : 0 < j) (hr : j ≤ r)
    (hn : Near x y 1) :
    ∃ v w, proj L v = anchor A r x ∧ proj L w = anchor A r y ∧
      Walk (Geometry.side (Geometry.point x) (20*j) (Tiles A)) v w := by
  obtain ⟨i,hi,hs⟩ := ht.lift hj hr
  obtain ⟨hx,hv⟩ := anchor_min hs hi
  obtain ⟨hy,hw⟩ := anchor_min hs (hn.symm.trans hi)
  obtain ⟨v,h1,h2⟩ := lift_in (c := Geometry.point x) (by rw [proj_point]; exact hx :
    Near (proj L (Geometry.point x)) (anchor A r x) (3*j))
  obtain ⟨w,h3,h4⟩ := lift_in (c := Geometry.point x) (by rw [proj_point]; exact hn.trans hy :
    Near (proj L (Geometry.point x)) (anchor A r y) (1+(1+3*j)))
  rw [← h2] at hv
  rw [← h4] at hw
  exact ⟨v,w,h2,h4,connect (ht j le_rfl hr) (by omega) (hv.at_lift.reduce hr)
    ((hv.at_lift.reduce hr).long_inside h1 (by omega))
    ((hw.at_lift.reduce hr).long_inside h3 (by omega)) (h1.mono (by omega))⟩

end Dyson.Core.Bridge
