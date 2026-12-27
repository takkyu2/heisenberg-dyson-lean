module
public import Dyson.Link.Fill
public import Dyson.Core.Extension.Bands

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

open Dyson.Core.Bridge (Tiles anchor anchor_min Tall Tower)
open Dyson.Core.Extension (freq)
open Dyson.Core.Sizing (index)

def foot (g : Grid L s) (a : Play L) (x : Site L) :=
  anchor (Safe g a) (top L s) x

def place (g : Grid L s) (a : Play L) (x : Site L) :=
  if x ∉ a.2 ∧ Near x (foot g a x) (width s) then x else fill s a.2 (foot g a x)

def ext (g : Grid L s) (a : Play L) (f : Site L → ℝ) (x : Site L) :=
  f (place g a x)

theorem post_safe (hp : Post g a₁ x) : Safe g a₁ x := by
  obtain ⟨v,rfl,h⟩ := hp
  exact h.opened

theorem foot_self (hp : Post g a₁ x) : foot g a₁ x = x := by
  obtain ⟨v,hv,he⟩ := near_iff.mp (anchor_min hp (Near.self x 0)).1
  have ht : v = 0 := by
    funext i;have := hv i;simp only [Pi.zero_apply] at *;omega
  rw [ht,map_zero,add_zero] at he
  exact he.symm

theorem ext_post (hp : Post g a₁ x) (f : Site L → ℝ) :
    ext g a₁ f x = f (fill s a₁.2 x) := by
  rw [ext,place,foot_self hp];split
  next h => rw [fill_free _ h.1]
  rfl

theorem ext_eq (hp : Post g a₁ x) (hy : Near y x (width s)) (hi : y ∉ a₁.2) (f : Site L → ℝ) :
    ext g a₁ f y = f y := by
  rw [ext,place,ite_eq_left ⟨hi,(anchor_min hp hy).1⟩]

def depth (g : Grid L s) (a : Play L) (x : Site L) :=
  if h : ∃ j, Supported g a x j then Nat.find h else 0

def zone (g : Grid L s) (a : Play L) (x : Site L) := lengthAt s (depth g a x)

theorem level (hw : Well g a₁) (x : Site L) :
    depth g a₁ x ≤ index L ∧ Supported g a₁ x (depth g a₁ x) := by
  have he : ∃ j, Supported g a₁ x j := ⟨_,hw x⟩
  rw [depth,dite_eq_left he]
  exact ⟨Nat.find_min' he (hw x),Nat.find_spec he⟩

theorem smaller (hj : depth g a₁ x = j+1) : ¬Supported g a₁ x j := by
  intro hh
  have he : ∃ k, Supported g a₁ x k := ⟨_,hh⟩
  rw [depth,dite_eq_left he] at hj
  have := Nat.find_min' he hh;omega

theorem depth_le (g : Grid L s) (a : Play L) (x : Site L) (hj : index L < depth g a x) :
    ¬ Well g a := fun hw => hj.not_ge (level hw x).1

theorem Frame.depth_bound (hc : Frame g hh C) (hj : j ≤ index L) (x : Site L) :
    g.lot hh (fun a => one (depth g a x = j)) ≤ freq j := by
  cases j with
  | zero => exact Avg.le _ fun _ => one_le _
  | succ j =>
    apply le_trans _ (hc.regular.depth (j:=j) (by omega) x)
    apply Avg.mono;intro a;exact one_mono smaller

theorem zone_min (hs : Base s) (g : Grid L s) (a : Play L) (x : Site L) :
    100 ≤ zone g a x ∧ width s ≤ zone g a x := by
  unfold zone
  have := length_min s (depth g a x)
  have h := hs.wide;omega

theorem rise (hw : Well g a₁) (x : Site L) :
    Tower (Safe g a₁) x (zone g a₁ x) (top L s) ∧ zone g a₁ x ≤ top L s :=
  ⟨fun t hl hu => (level hw x).2 t hl (by omega),length_le _ (level hw x).1⟩

theorem access (hs : Base s) (hw : Well g a₁) (x : Site L) :
    Near x (foot g a₁ x) (3*zone g a₁ x) ∧ Post g a₁ (foot g a₁ x) := by
  obtain ⟨ht,hr⟩ := rise hw x
  obtain ⟨y,hy,hp⟩ := ht.lift (by have := (zone_min hs g a₁ x).1;omega) hr
  exact anchor_min hp hy

end Dyson.Link
