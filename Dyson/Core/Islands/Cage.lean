module
public import Dyson.Core.Extension.K5

@[expose] public section
noncomputable section
namespace Dyson.Core.Islands
open Finset Matrix Network Exposure HalfPlane Ports Pin Quantum Filter Topology Pass Real Bridge
open Dyson.Core.Geometry hiding radius localSum long
open Arch Sweeps Dilute Watch Dyson.Core.Pointed Refresh
open Shelves Extension
open scoped Classical

set_option linter.unusedSectionVars false
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {L n k j d m N U : ℕ} [NeZero L] {s h p z δ : ℝ}
variable {M : Model} {φ : Filter Model}
variable {hp : p ∈ Set.Icc (0:ℝ) 1} {T W : Rows L hp n}
variable {B : Finset (Site L)} {x : Site L} {i : (many L hp n).Ω}
open Sizing
variable {hs : Bracket s m}
variable {α : Type} {ε X Y : ℝ}
open Ledger (one_nn)
variable {a : Root M} {r : ℕ}
variable {b : Root M} {U' : Root M → ℝ} {v : Point} {l : Strip L}
variable {F G : Root M → ℝ} {s₁ b₀ : ℝ} {w : Point}
variable {q : ℕ} {C : ℝ}
variable {R : ℕ} {i y : Site L} {A : Site L → Prop} {c u : Point} {S T : Region}

open Extension (radius localSum)

def Refuge (S : Region) (j : ℕ) := ∀ v, Walk (opp S) 0 v → near 0 v j

theorem blocks (hw : NoWall c (20*j) (Tiles A) j) (hj : 0 < j)
    (hv : near c v (3*j)) (ht : reaches (Tiles A) (2*r) v) (hr : j ≤ r)
    (hu : Walk (opp (Tiles (Tall A r))) c u) :
    near c u (2*j) := by
  let Q := Geometry.side c (20*j) (opp (Tiles (Tall A r)))
  have hq : Q c := ⟨near_self _ _,hu.first⟩
  by_contra hn
  obtain ⟨x,y,hx,he,hy,ho⟩ := hu.initial (B:=box c (2*j)) (near_self _ _) hn
  have hx' : Walk Q c x := hx.mono fun _ h => ⟨near.mono h.2 (by omega),h.1⟩
  have hy' : Walk Q c y := hx'.more he ⟨((show near c x (2*j) from hx.last.2).trans
    he.short).mono (by omega),hy⟩
  have hl : Geometry.long (Walk Q c) j := Geometry.long.pair (.start hq) hy' (by rwa [← two_mul])
  have hz := ht.reduce (by omega : j ≤ 2*r)
  obtain ⟨z,hb,hc⟩ := join_set (by omega : j < 20*j) hw
    (A:=Geometry.side c (20*j) (Tiles A))
    (fun _ h => h.1) (fun _ h g => ⟨h,g⟩) (x := v) ⟨hv.mono (by omega),hz.opened⟩
    (hz.long_inside hv (by omega)) (component_connected _ c) (fun _ h => h.last.1) hl
  apply hb.last.2
  have hg : Walk (Tiles A) z v := hc.back.mono fun _ h => h.2
  refine ⟨z,rfl,?_⟩
  by_cases hn : near z v (2*r)
  · obtain ⟨w,hw,hn'⟩ := ht
    exact ⟨w,hg.trans hw,fun k => hn' ((hn.symm.trans k).mono (by omega))⟩
  exact ⟨v,hg,by rwa [← two_mul]⟩

theorem refuge (ht : Tower A i j (2*r)) (hj : 0 < j) (hr : j ≤ r) :
    Refuge (readAt (Tall A r) i) (2*j) := by
  obtain ⟨y,hy,hh⟩ := ht.lift hj (by omega)
  let x := Geometry.point i
  have he : proj L x = i := proj_point _
  obtain ⟨v,hv,hq⟩ := lift_in (c:=x) (by rwa [he] : Near (proj L x) y (3*j))
  rw [← hq] at hh
  intro w hw
  have hg : Walk (opp (Tiles (Tall A r))) x (x+w) := by
    simpa only [add_zero] using (travel hw x).mono (B:=opp (Tiles (Tall A r))) (fun z h => by
      simpa [opp,Tiles,readAt,Located.locate,he,sub_eq_add_neg,add_comm,add_left_comm] using h)
  have hi := blocks (ht j le_rfl (by omega)) hj hv hh.at_lift hr hg
  change near x (x+w) _ at hi
  simpa only [neg_add_cancel,neg_add_cancel_left] using hi.shift (-x)

def wall (m k : ℕ) := rise (roof m) (posts m k)
theorem wall_eq (m k : ℕ) (a : Root M) :
    mask a (wall m k) = readAt (Tall (land (posts m k) a) (roof m M)) a.i := by
  funext v;exact propext (rise_eq _ _ _)

theorem room (ha : Band m k j a) : Refuge (mask a (wall m k)) (2*radius m j) := by
  rw [wall_eq]; exact refuge ha.tower (radius_pos ..) ha.size

end Dyson.Core.Islands
