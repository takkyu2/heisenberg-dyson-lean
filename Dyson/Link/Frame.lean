module
public import Dyson.Link.Scale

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

structure Frame (g : Grid L s) (hh : 0 ≤ h) (C : ℝ) : Prop where
  regular : Ramp.Regular g hh C
  scale : Scale s

def Valid (g : Grid L s) (a : Play L) :=
  a.1.length = g.n+g.n ∧ travel a.2 a.1 = a.2 ∧ Timely g a.1 ∧ Well g a

theorem Frame.full (hc : Frame g hh C) : 100*width s < L := by
  have ht : 20*width s ≤ top L s := length_min ..
  have := hc.regular.room
  omega

theorem Frame.big (hc : Frame g hh C) : 82 < L := by
  have := hc.full
  have h₀ := hc.scale.base.wide
  omega

theorem Frame.span (hc : Frame g hh C) : 2*Link.span s < L := by
  have := hc.full
  have h1 := hc.scale.low
  have h2 := hc.scale.room
  omega

theorem Frame.under (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (hi : Census.Shield g.p i s (r,B)) : Census.Under g.p s r B i :=
  hc.regular.clean.under hc.scale.scope hr hi

theorem Frame.share (hc : Frame g hh C) (hr : r.length = g.n+g.n)
    (hs : Census.Under g.p s r B i)
    (hx : Near i x (15*radius s)) (hy : Near i y (15*radius s))
    (he : x ∉ B) (hf : y ∉ B) (h : Near x y (20*Link.span s)) :
    Over (1/2) (course g.p B r) x y := by
  apply over_distance
  have ht : Land.duration g.p r = s := by rw [Land.duration,hr,g.length]
  apply (tv_join hs ht hx hy he hf h).trans
  have hp := hc.scale.base.pt
  rw [Flat.shade,hr,g.length,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc]
  have he : 3*(20*(Link.span s:ℝ))*3 / √(1+s) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)];linarith [hc.scale.upper,Nat.cast_nonneg (α:=ℝ) (Link.span s)]
  linarith [hc.scale.tv]

theorem ball_exact (hL : 2*R < L) (x : Site L) : ((ball x R).card:ℝ) = Geometry.vol R := by
  unfold Geometry.ball
  rw [card_image_iff.mpr,card_real]
  intro i hi j hj h
  exact proj_inj hL 0 hi hj (add_left_cancel h)

def openBox (s : ℝ) (B : Finset (Site L)) (x : Site L) := ball x (span s) \ B

theorem Frame.plenty (hc : Frame g hh C) (hs : Census.Under g.p s r B x) :
    (Link.span s:ℝ)^3 ≤ (openBox s B x).card := by
  have h1 : ((ball x (Link.span s) ∩ B).card:ℝ) ≤ Growth.factor s := by
    apply le_trans _ hs.group.few;apply Nat.cast_le.mpr;apply card_le_card
    exact inter_subset_inter (ball_mono x (by have := hc.scale.room;omega)) Subset.rfl
  have h2 : ((ball x (Link.span s) ∩ B).card:ℝ) + (openBox s B x).card =
      Geometry.vol (Link.span s) := by
    rw [← ball_exact hc.span x,← Nat.cast_add,openBox,card_inter_add_card_sdiff]
  have h3 : (2*(Link.span s:ℝ))^3 ≤ Geometry.vol (Link.span s) :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  linarith [hc.scale.sparse,pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Link.span s)) 3]

end Dyson.Link
