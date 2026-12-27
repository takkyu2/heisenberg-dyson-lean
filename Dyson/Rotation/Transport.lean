module
public import Dyson.Influx.Tail

@[expose] public section
noncomputable section
namespace Dyson.Rotation
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Cubic (e₁ e₂ e₃ dirs mode Wave)
open Dyson.Bloch (reduce ptr reduce_add reduce_sub reduce_step)
open Function
open Dyson.Gas Dyson.Core.Arc Dyson.Core.Network Matrix
open Dyson.Screen
open Dyson.Entry
open Dyson.Information
open Dyson.Core.Revelation (Closed inside vacancy part_vacancy domain)
open Dyson.Core.Layer (phase phase_pos)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N : ℕ} [NeZero L] {t d h s C ε : ℝ} {k : Wave}
variable {i x y : Site L} {u v p q e : Cubic.Site} {α β : Type}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {F G : Story L → ℝ}
variable {B D : Finset (Site L)} {X Y : Aug (Site L)} {z : ℝ}
variable {A U : M (Site L)} {K : ℝ}
variable {J : ℕ} {ρ : ℝ}
variable {hh : 0 ≤ h}

@[simp] theorem travel_back (B : Finset (Site L)) (r : Story L) :
    travel (travel B r) r.reverse = B := by
  rw [travel,travel,image_image,show dest r.reverse ∘ dest r = id from funext (dest_reverse r),
    image_id]

@[simp] theorem back_travel (B : Finset (Site L)) (r : Story L) :
    travel (travel B r.reverse) r = B := by simpa using travel_back B r.reverse

def carry (r : Story L) : Equiv.Perm (Finset (Site L)) where
  toFun B := travel B r
  invFun B := travel B r.reverse
  left_inv B := travel_back B r
  right_inv B := back_travel B r

@[simp] theorem travel_card (B : Finset (Site L)) (r : Story L) :
    (travel B r).card = B.card := card_image_of_injective _ (dest r).injective

theorem travel_subset (r : Story L) : travel B r ⊆ travel D r ↔ B ⊆ D := by
  exact ⟨fun h _ hi => mem_travel.mp (h (mem_travel.mpr hi)),fun h => image_mono (dest r) h⟩

theorem rotate_fixed (B : Finset (Site L)) (r w : Story L) :
    Closed (roll (w++r)) (travel B r) ↔ Closed (roll (r++w)) B := by
  change travel (travel B r) (w++r) = (carry r) B ↔ travel B (r++w) = B
  rw [travel_join,travel_join];exact (carry r).injective.eq_iff

theorem reverse_fixed (B : Finset (Site L)) (r : Story L) :
    Closed (roll r.reverse) B ↔ Closed (roll r) B := by
  change travel B r.reverse = B ↔ travel B r = B
  constructor
  · intro h;simpa using (congrArg (fun D => travel D r) h).symm
  · intro h;simpa using (congrArg (fun D => travel D r.reverse) h).symm

theorem rotate_count (B : Finset (Site L)) (r w : Story L) :
    (inside (roll (w++r)) (travel B r)).card = (inside (roll (r++w)) B).card := by
  have he : inside (roll (w++r)) (travel B r) = (inside (roll (r++w)) B).image (carry r) := by
    ext D;obtain ⟨D,rfl⟩ := (carry r).surjective D
    rw [show ∀ S : Finset (Finset (Site L)), carry r D ∈ S.image (carry r) ↔ D ∈ S from fun S => by simp]
    simp only [Revelation.inside,Revelation.domain,mem_filter,mem_univ,true_and,
      carry,Equiv.coe_fn_mk,rotate_fixed,travel_subset]
  rw [he,card_image_of_injective _ (carry r).injective]

theorem reverse_count (B : Finset (Site L)) (r : Story L) :
    inside (roll r.reverse) B = inside (roll r) B := by
  ext; simp only [Revelation.inside,Revelation.domain,mem_filter,reverse_fixed]

end Dyson.Rotation
