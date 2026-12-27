module
public import Dyson.Ramp.Window
public import Dyson.Core.Watch.Stalk

@[expose] public section
noncomputable section
namespace Dyson.Ramp
open Finset Filter Topology Real Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Rotation (Slow)
open Dyson.Speed
open Dyson.Growth Dyson.Census
open Dyson.Alarm (Quiet Rings Cooled)
open Dyson.Core.Bridge (Thin Ticket Tally Enters Apart book unitAt unit_growth unit_size rangeAt
  range_choice range_power stack book_stack enter_stack tally_stack tax)
open Dyson.Core.Arch (casesAt range_jump range_mono cases_bound safeRate)
open Dyson.Core.Dilute (Bracket Pinned)
open Dyson.Core.Bridge (Tower Tall)
open scoped Classical

set_option linter.unusedSectionVars false
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε : ℝ}
variable {μ : Mesh L} {r w : Story L} {a b : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
attribute [local irreducible] Geometry.ball book choices
set_option exponentiation.threshold 600
variable {g : Grid L s} {hh : 0 ≤ h} {G₁ G₂ : Ticket L} {a₁ : Play L}
variable {p₁ p₂ p₃ : Point} {b₀ : ℕ}

def Post (g : Grid L s) (a : Play L) (x : Site L) := Tall (Safe g a) (top L s) x

structure Regular (g : Grid L s) (hh : 0 ≤ h) (C : ℝ) : Prop where
  base : Base s
  clean : Clean g hh C
  short : Short g
  sparse : SparseLaw g hh
  room : 6*top L s < L
  levels : levelAt s ≤ Sizing.index L

theorem regular : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, ∀ hh : 0 < h,
    ∀ᶠ k in atTop, ∀ᶠ g in fine (Core.side k) s, Regular g hh.le C := by
  obtain ⟨C,hC,hc⟩ := clean
  refine ⟨C,hC,?_⟩
  filter_upwards [base,hc,sparse_law] with s hs hu hp h hh
  filter_upwards [hu h hh,hp h hh,Dilute.side_top.eventually (enough s),
    (Sizing.index_top.comp Dilute.side_top).eventually (eventually_ge_atTop (levelAt s))]
    with k hk h₁ h₂ h₃
  filter_upwards [hk,h₁,short hs (Core.side k)] with g hg hf hl using ⟨hs,hg,hl,hf,h₂,h₃⟩

theorem Regular.rare (hu : Regular g hh C) :
    g.lot hh (fun a => one (¬Well g a)) ≤ loss L :=
  well_risk hu.base hu.short hu.sparse hu.room

theorem Regular.depth (hu : Regular g hh C) (hj : j ≤ Sizing.index L) (x : Site L) :
    g.lot hh (fun a => one (¬Supported g a x j)) ≤ 2*safeRate j :=
  tower_risk hu.base hu.short hu.sparse hu.room hj x

theorem post_of (hs : Base s) (hl : levelAt s ≤ Sizing.index L)
    (ht : Supported g a₁ x (levelAt s))
    (hp : ∀ y, Near x y (window s) → Shield g.p y s a₁ ∧ Cooled g.p (width s) a₁.1 y) :
    Post g a₁ x := by
  let j := lengthAt s (levelAt s)
  have hj : 0 < j := by have := hs.wide;have := length_min s (levelAt s);unfold j;omega
  have he : j ≤ top L s := length_le s hl
  apply Watch.grows (show Tower (Safe g a₁) x j (top L s) from
    fun t h1 h2 => ht t h1 (by omega)) hj he
  let v := Geometry.point x
  refine ⟨v,proj_point _,ray v (0,true) (2*j+1),ray_walk ?_,?_⟩
  · intro k hk
    have hh : Near x (proj L (ray v (0,true) k)) (2*j+1) := by
      simpa only [v,proj_point] using project_near L ((ray_near v (0,true) k).mono hk)
    exact ⟨fun y hy => (hp y (hh.trans hy)).2,Or.inl fun y hy => (hp y (hh.trans hy)).1⟩
  intro hn
  have := hn 0
  change _ ≤ _ ∧ _ ≤ _ at this
  simp only [ray,Function.update_self,if_true] at this
  omega

theorem split_event {P U V : Prop} (he : P → U ∨ V) :
    one P ≤ one U + one V := by
  unfold Ledger.one;split_ifs <;> norm_num;tauto

theorem Regular.local_prob (hu : Regular g hh C) (x : Site L) :
    g.lot hh (fun a => one (¬Post g a x)) ≤ exposed C s := by
  let P (y : Site L) (a : Play L) := ¬(Shield g.p y s a ∧ Cooled g.p (width s) a.1 y)
  have he (y : Site L) : g.lot hh (fun a => one (P y a)) ≤ risk C s + dust s := by
    apply le_trans _ (add_le_add (hu.clean.safe y) (hu.short.cool hu.base hh y))
    rw [← Avg.add];apply Avg.mono;intro a;exact split_event not_and_or.mp
  let D := ball x (window s)
  have hj := Census.union_est (fun a => ∃ y ∈ D, P y a) P (g.lot hh) D
    (fun _ h => h) (fun y _ => he y)
  have hn := ((g.lot hh).ge (fun a => one_nn (P x a))).trans (he x)
  apply le_trans _ (add_le_add ((hu.depth hu.levels x).trans
    (mul_le_mul_of_nonneg_left (level_rate s) (by norm_num : (0:ℝ) ≤ 2)))
    (hj.trans (mul_le_mul_of_nonneg_right (Bridge.card_ball _ _) hn)))
  rw [← Avg.add];apply Avg.mono;intro a
  apply split_event;intro ha
  by_contra! hc
  exact ha (post_of hu.base hu.levels hc.1 (fun y hy => hc.2 y hy))

end Dyson.Ramp
