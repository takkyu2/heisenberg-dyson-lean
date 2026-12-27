module
public import Dyson.Link.Place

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

theorem place_near (hs : Scale s) (hw : Well g a₁) (x : Site L) :
    Near x (place g a₁ x) (4*zone g a₁ x) := by
  have hn := (access hs.base hw x).1
  have h1 := hs.room
  have h2 := hs.low
  have h3 := (zone_min hs.base g a₁ x).2
  rw [place];split
  · exact Near.self ..
  exact (hn.trans (fill_near ..)).mono (by omega)

variable {b₁ : Site L}

theorem Frame.control (hc : Frame g hh C) (hv : Valid g a₁) (he : Near x i (20*j))
    (hs : Safe g a₁ i) (hj : width s ≤ j)
    (hy : Near i y (width s)) (ha : y ∉ a₁.2)
    (h₁ : Near i b₁ (width s)) (h₂ : b₁ ∉ a₁.2) (f : Site L → ℝ) :
    |f y-f b₁| ≤ charge s*√(around (24*j) (row g.p a₁.2 a₁.1 f) x) :=
  hc.safe hv.1 hv.2.2.1 hs hy h₁ ha h₂ f (fun z hz =>
    near_le (row_nn _ _ _ _) ((he.trans hz).mono (by omega)))

theorem Frame.tip_error (hc : Frame g hh C) (hv : Valid g a₁)
    (hj : width s ≤ j) (hn : Near x (foot g a₁ y) (20*j))
    (f : Site L → ℝ) :
    |ext g a₁ f y-f (fill s a₁.2 (foot g a₁ y))| ≤
      charge s*√(around (24*j) (row g.p a₁.2 a₁.1 f) x) := by
  have he := post_safe (access hc.scale.base hv.2.2.2 y).2
  have h1 := hc.scale.low
  have h2 := hc.scale.room
  rw [ext,place];split
  next h =>
    exact hc.control hv hn he hj h.2.symm h.1 ((fill_near ..).mono (by omega))
      (hc.fill_safe hv.1 he) f
  rw [sub_self,abs_zero];exact mul_nonneg (charge_nn _) (sqrt_nonneg _)

theorem Frame.gradient (hc : Frame g hh C) (hv : Valid g a₁) (h : Near x y 1)
    (f : Site L → ℝ) :
    |ext g a₁ f x-ext g a₁ f y| ≤ (Geometry.vol (20*zone g a₁ x)+2) *
      (charge s*√(around (24*zone g a₁ x) (row g.p a₁.2 a₁.1 f) x)) := by
  let j := zone g a₁ x
  have hj : width s ≤ j := (zone_min hc.scale.base g a₁ x).2
  have hj' : 0 < j := lt_of_lt_of_le (by have := hc.scale.base.wide;omega) hj
  obtain ⟨ht,hr⟩ := rise hv.2.2.2 x
  obtain ⟨v,w,hv',hw',hp⟩ := ht.anchor_path hj' hr h
  let t := charge s*√(around (24*j) (row g.p a₁.2 a₁.1 f) x)
  have hl : 0 ≤ t := mul_nonneg (charge_nn _) (sqrt_nonneg _)
  have hy : ∀ u, near (Geometry.point x) u (20*j) → Near x (proj L u) (20*j) :=
    fun _ hh => by simpa only [proj_point] using project_near L hh
  have hx := hy _ hp.first.1
  have hy' := hy _ hp.last.1
  rw [hv'] at hx;rw [hw'] at hy'
  have h₁ := hc.tip_error hv hj hx (y:=x) f
  have h₂ := hc.tip_error hv hj hy' (y:=y) f
  have h₃ : |f (fill s a₁.2 (proj L v))-f (fill s a₁.2 (proj L w))| ≤
      Geometry.vol (20*j)*t := by
    apply Bridge.path_bound (f:=fun z => f (fill s a₁.2 (proj L z))) hp hl
    intro u b hu _ ha hb he
    have h0 := hc.scale.big
    have h1 := hc.scale.low
    have h2 := hc.scale.room
    exact hc.control hv (hy _ hu) ha hj ((fill_near ..).mono (by omega))
      (hc.fill_safe hv.1 ha) (((project_near L he.short).trans (fill_near ..)).mono (by omega))
      (hc.fill_safe hv.1 hb) f
  rw [hv',hw'] at h₃
  change |ext g a₁ f x-ext g a₁ f y| ≤ (Geometry.vol (20*j)+2)*t
  apply (abs_sub_le _ (f (fill s a₁.2 (foot g a₁ x))) _).trans
  rw [abs_sub_comm (ext g a₁ f y)] at h₂
  exact (add_le_add h₁ ((abs_sub_le _ (f (fill s a₁.2 (foot g a₁ y))) _).trans
    (add_le_add h₃ h₂))).trans_eq (by unfold t;ring)

end Dyson.Link
