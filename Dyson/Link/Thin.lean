module
public import Dyson.Link.Walk

@[expose] public section
noncomputable section
namespace Dyson.Link
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Core.Network (M)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}
variable {f v E : Site L → ℝ} {z q p : ℝ} {U V : M (Site L)}
variable {A : Site L → Prop} {α : Type}

open Dyson.Core.Bridge (Tiles Thin lift_in path_bound neighbor Adj)

theorem near_base (hs : Base s) (hu : Short g) (hr : r.length = g.n+g.n)
    (ht : Timely g r) (ha : Adj x y) (hi : x ∉ B) (hj : y ∉ B)
    (hx : Quiet x (r.take (stage g))) (hy : Quiet y (r.take (stage g)))
    (f : Site L → ℝ) (hu₁ : row g.p B r f x ≤ p) (hu₂ : row g.p B r f y ≤ p) :
    |f x-f y| ≤ 4*√p/√(slot s) := by
  have hq := (quiet_common hs hu hr ht ha hi hj hx hy).diff f
  have hh := (row_nn ..).trans hu₁
  have hp := slot_pos hs.pt
  rw [le_div_iff₀ (sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,sq_sqrt hp.le,mul_pow,sq_sqrt hh]
  linarith

theorem thin_fence (hL : 82 < L) {c : Point} (hs : Weak g a₁ (proj L c)) :
    NoWall c (4*width s) (holes a₁.2) 20 := by
  intro a v ha
  by_contra hn
  have hw : Wall a₁.2 a v := ha.mono fun _ hi => not_not.mp hi.2
  obtain ⟨S,hS,hb,_⟩ := leaf hw hn (by omega)
  have hu := mem_powersetCard.mp (show S ∈ (ball (proj L a) 24).powersetCard 6 from hS)
  exact (hs _ (project_near L ha.first.1)).1 ⟨S,
    mem_powersetCard.mpr ⟨hu.1.trans (ball_mono _ (by decide)),hu.2⟩,hb⟩

theorem thin_center (hs : Base s) (hL : 82 < L) (hw : Weak g a₁ x) :
    ∃ y, Near x y 60 ∧ y ∉ a₁.2 := by
  have hc : Weak g a₁ (proj L (Geometry.point x)) := by rwa [proj_point]
  obtain ⟨i,hi,hj⟩ := Geometry.crossing (by decide : 0 < 20)
    ((thin_fence hL hc).smaller (by have := hs.wide; omega))
  exact ⟨proj L i,by simpa only [proj_point] using project_near L hi,hj.opened⟩

theorem thin_path (hs : Base s) (hL : 82 < L) {c v w : Point} (hw : Weak g a₁ (proj L c))
    (hx : near c v (width s)) (hy : near c w (width s))
    (hi : holes a₁.2 v) (hj : holes a₁.2 w) :
    Walk (Geometry.side c (4*width s) (holes a₁.2)) v w := by
  have hd := hs.wide
  have he (i : Point) (hn : near c i (width s)) (hh : holes a₁.2 i) :
      reaches (holes a₁.2) 20 i := by
    by_contra ht
    exact (hw _ (project_near L (hn.mono (by omega)))).1 (short_witness hL hh ht)
  have h1 := he v hx hi
  have h2 := he w hy hj
  exact connect (thin_fence hL hw) (by omega) h1 (h1.long_inside hx (by omega))
    (h2.long_inside hy (by omega)) (hx.mono (by omega))

theorem thin_diff (hs : Base s) (hu : Short g) (hr : r.length = g.n+g.n)
    (ht : Timely g r) (hL : 82 < L) (hw : Weak g (r,B) i)
    (hx : Near i x (width s)) (hy : Near i y (width s)) (hi : x ∉ B) (hj : y ∉ B)
    (f : Site L → ℝ) (hE : ∀ x, Near i x (4*width s) → row g.p B r f x ≤ p) :
    |f x-f y| ≤ Geometry.vol (4*width s)*(4*√p/√(slot s)) := by
  obtain ⟨v,hv,rfl⟩ := lift_in (c:=Geometry.point i) (by rwa [proj_point] :
    Near (proj L (Geometry.point i)) x (width s))
  obtain ⟨w,hw',rfl⟩ := lift_in (c:=Geometry.point i) (by rwa [proj_point] :
    Near (proj L (Geometry.point i)) y (width s))
  have he := thin_path hs hL (c:=Geometry.point i) (a₁:=(r,B)) (g:=g)
    (by rwa [proj_point]) hv hw' hi hj
  apply path_bound (f:=fun v => f (proj L v)) he (by positivity)
  intro a b ha hb h1 h2 h3
  have hn := project_near L ha
  have hm := project_near L hb
  rw [proj_point] at hn hm
  exact near_base hs hu hr ht (neighbor h3 _) h1 h2 (hw _ hn).2 (hw _ hm).2 f
    (hE _ hn) (hE _ hm)

end Dyson.Link
