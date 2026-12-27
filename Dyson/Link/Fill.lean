module
public import Dyson.Link.Frame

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
open Dyson.Growth (radius factor)
open Dyson.Ramp (width)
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

def fill (s : ℝ) (B : Finset (Site L)) (x : Site L) :=
  if x ∈ B then
    if h : (openBox s B x).Nonempty then h.choose else x
  else x

theorem fill_free (s : ℝ) (hx : x ∉ B) : fill s B x = x := by rw [fill,ite_eq_right hx]

theorem fill_near (s : ℝ) (B : Finset (Site L)) (x : Site L) :
    Near x (fill s B x) (span s) := by
  rw [fill];split_ifs with _ h
  · exact (mem_sdiff.mp h.choose_spec).1
  all_goals exact Near.self ..

theorem fill_hole (he : (openBox s B x).Nonempty) : fill s B x ∉ B := by
  by_cases hx : x ∈ B
  · rw [fill,ite_eq_left hx,dite_eq_left he];exact (mem_sdiff.mp he.choose_spec).2
  rw [fill_free _ hx];assumption

theorem Frame.fill_good (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (hi : Census.Shield g.p i s (r,B)) : fill s B i ∉ B := by
  apply fill_hole
  have := NeZero.pos (Link.span s)
  exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) (hc.plenty (hc.under hr hi))))

theorem Frame.fill_safe (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (hi : Safe g (r,B) i) : fill s B i ∉ B := by
  rcases hi.2 with h|h
  · exact hc.fill_good hr (h _ (Near.self ..))
  obtain ⟨x,hx,hy⟩ := thin_center hc.scale.base hc.big h
  exact fill_hole ⟨x,mem_sdiff.mpr ⟨hx.mono (by have := hc.scale.big;omega),hy⟩⟩

theorem Over.inside (ho : Over (1/2) (course μ B r) x y)
    (hx : row μ B r f x ≤ p) (hy : row μ B r f y ≤ p) : |f x-f y| ≤ 4*√p := by
  have hp := (row_nn ..).trans hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hp]
  linarith [ho.diff f]

theorem Frame.strong (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (hs : Strong g (r,B) i)
    (hx : Near i x (width s)) (hy : Near i y (width s)) (hi : x ∉ B) (hj : y ∉ B)
    (f : Site L → ℝ) (hE : ∀ x, Near i x (4*width s) → row g.p B r f x ≤ p) :
    |f x-f y| ≤ Geometry.vol (4*width s)*(4*√p) := by
  have h0 := hc.scale.room
  have h1 := hc.scale.low
  have h2 := hc.scale.big
  obtain ⟨u,hu,rfl⟩ := Bridge.lift_in (c:=Geometry.point i) (by rwa [proj_point] :
    Near (proj L (Geometry.point i)) x (width s))
  obtain ⟨v,hv,rfl⟩ := Bridge.lift_in (c:=Geometry.point i) (by rwa [proj_point] :
    Near (proj L (Geometry.point i)) y (width s))
  let c := Geometry.point i
  have hw : Walk (Geometry.side c (4*width s) (box c (width s))) u v :=
    (walk_box hu hv).mono (fun _ ha => ⟨near.mono ha (by omega),ha⟩)
  rw [← fill_free s hi,← fill_free s hj]
  apply Bridge.path_bound (f:=fun w => f (fill s B (proj L w))) hw (by positivity)
  intro a b _ _ ha hb hab
  have hn : Near i (proj L a) (width s) := by simpa [c] using project_near L ha
  have hm : Near i (proj L b) (width s) := by simpa [c] using project_near L hb
  have h3 := hs _ (hn.mono (by omega))
  have h4 := hs _ (hm.mono (by omega))
  have hu := fill_near s B (proj L a)
  have hv := fill_near s B (proj L b)
  have ht := project_near L hab.short
  apply Over.inside (hc.share hr (hc.under hr h3)
    (hu.mono (by omega)) ((ht.trans hv).mono (by omega))
    (hc.fill_good hr h3) (hc.fill_good hr h4) ((hu.symm.trans (ht.trans hv)).mono (by omega)))
  · exact hE _ ((hn.trans hu).mono (by omega))
  exact hE _ ((hm.trans hv).mono (by omega))

def charge (s : ℝ) := Geometry.vol (4*width s) * (4+4/√(slot s))

theorem charge_nn (s : ℝ) : 0 ≤ charge s := by
  have := Bridge.vol_one (4*width s)
  unfold charge Geometry.vol;positivity

theorem Frame.safe (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (ht : Timely g r) (hs : Safe g (r,B) i)
    (hx : Near i x (width s)) (hy : Near i y (width s)) (hi : x ∉ B) (hj : y ∉ B)
    (f : Site L → ℝ) (hE : ∀ x, Near i x (4*width s) → row g.p B r f x ≤ p) :
    |f x-f y| ≤ charge s*√p := by
  unfold charge;rw [mul_assoc,add_mul,div_mul_eq_mul_div]
  have hv := zero_le_one.trans (Bridge.vol_one (4*width s))
  rcases hs.2 with h|h
  · exact (hc.strong hr h hx hy hi hj f hE).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hv)
  exact (thin_diff hc.scale.base hc.regular.short hr ht hc.big h hx hy hi hj f hE).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hv)

end Dyson.Link
