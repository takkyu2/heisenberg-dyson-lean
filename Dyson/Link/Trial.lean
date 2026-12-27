module
public import Dyson.Link.Depth
public import Dyson.Contact.Norm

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

theorem delay (L : ℕ) [NeZero L] (hs : 0 < s) (hh : 0 ≤ h) :
    ∀ᶠ g : Grid L s in fine L s, g.lot hh (fun a => one (¬Timely g a.1)) ≤ Ramp.loss L := by
  have hp := half_pos (slot_pos hs)
  have hd := (Grid.vanishes L s).mul_const (Census.high L h * (s * Fintype.card (Edge L)))
  rw [zero_mul] at hd
  have he : 0 < Ramp.loss L := by
    have := NeZero.pos L
    unfold Ramp.loss Arch.safeRate;positivity
  filter_upwards [hd.eventually_le_const (mul_pos hp he)] with g hg
  apply le_of_mul_le_mul_left _ hp
  rw [← Avg.scale]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (Census.hits_mean g hh) g.p.nn).trans hg)
  rw [← Avg.scale]
  apply Avg.mono;intro a;rw [Ledger.one];split
  next hf => rw [mul_one];exact le_of_not_ge hf
  rw [mul_zero];exact mul_nonneg g.p.nn (hits_nn _)

structure Sample (g : Grid L s) (hh : 0 ≤ h) (C : ℝ) : Prop where
  frame : Frame g hh C
  stream : Contact.Bounds g hh
  rare : g.lot hh (fun a => one (¬Valid g a)) ≤ 2*Ramp.loss L

theorem sample : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h,
    ∀ᶠ k in atTop, ∀ᶠ g in fine (Core.side k) s, Sample g hh.le C := by
  obtain ⟨C,hC,hc⟩ := regular
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,scale,Contact.J3] with s he hs ht h hh
  filter_upwards [he h hh,ht h hh] with k hk hu
  filter_upwards [hk,hu,delay (Core.side k) hs.base.pt hh.le] with g hg h₁ h₂
  refine ⟨⟨hg,hs⟩,h₁,?_⟩
  rw [two_mul]
  apply le_trans _ (add_le_add h₂ hg.rare)
  rw [← Avg.add]
  apply play_mono;intro r hr B hb
  exact split_event fun h => not_and_or.mp fun h' => h ⟨hr,hb,h'⟩

end Dyson.Link
