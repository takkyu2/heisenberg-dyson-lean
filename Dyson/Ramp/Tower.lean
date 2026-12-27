module
public import Dyson.Ramp.Mass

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

def lengthAt (s : ℝ) (n : ℕ) := rangeAt (width s) n
def top (L : ℕ) (s : ℝ) := lengthAt s (Sizing.index L)
def Supported (g : Grid L s) (a : Play L) (x : Site L) (j : ℕ) :=
  Tower (Safe g a) x (lengthAt s j) (2*top L s)
def Well (g : Grid L s) (a : Play L) := ∀ x, Supported g a x (Sizing.index L)

theorem length_le (s : ℝ) (hj : j ≤ Sizing.index L) : lengthAt s j ≤ top L s :=
  range_mono _ hj

theorem length_min (s : ℝ) (j : ℕ) : 20*width s ≤ lengthAt s j :=
  Nat.mul_le_mul_left _ (unit_size _ _)

theorem tower (hs : Base s) (hl : 6*top L s < L) (hj : j ≤ Sizing.index L)
    (he : ∀ n ∈ Icc j (Sizing.index L), ¬ miss g a₁ n x) : Supported g a₁ x j := by
  have hd := hs.wide
  intro t hr hm
  by_contra hn
  obtain ⟨k,h₁,h₂⟩ := range_choice (by omega : 0 < width s) ((length_min s j).trans hr)
  have hk : j ≤ k := by
    by_contra! hf; have := range_mono (width s) (show k+1≤j from hf);unfold lengthAt at hr;omega
  have hh : k ≤ Sizing.index L := by
    by_contra! hf
    have hmon := range_mono (width s) (show Sizing.index L+1 ≤ k from hf)
    have := range_jump (width s) (Sizing.index L)
    have hmin := length_min s (Sizing.index L)
    unfold top lengthAt at hm;unfold lengthAt at hmin;omega
  exact he k (mem_Icc.mpr ⟨hk,hh⟩) (caseAt hn hd (by omega) h₁ h₂)

theorem union_one {Y : Type} {A : Prop} {D : Finset Y} {P : Y → Prop}
    (ha : A → ∃ i ∈ D, P i) : one A ≤ ∑ i ∈ D, one (P i) := by
  by_cases h : A
  · obtain ⟨i,hi,hp⟩ := ha h
    exact le_trans (by simp [Ledger.one,h,hp] : one A ≤ one (P i))
      (single_le_sum (fun _ _ => one_nn _) hi)
  rw [Ledger.one,ite_eq_right h]
  exact sum_nonneg fun _ _ => one_nn _

theorem tower_risk (hs : Base s) (hu : Short g) (hp : SparseLaw g hh)
    (hl : 6*top L s < L) (hj : j ≤ Sizing.index L) (x : Site L) :
    g.lot hh (fun a => one (¬Supported g a x j)) ≤ 2*safeRate j := by
  apply le_trans _ (Shelves.sum_safe j (Sizing.index L))
  apply le_trans _ (sum_le_sum (s:=Icc j (Sizing.index L)) fun n hn =>
    miss_bound hs hu hp ((length_le s (mem_Icc.mp hn).2).trans (by omega)) x)
  rw [← Avg.sum]
  apply Avg.mono;intro a
  apply union_one
  intro ha
  by_contra! he
  exact ha (tower hs hl hj he)

def loss (L : ℕ) := (L:ℝ)^3 * (2*safeRate (Sizing.index L))

theorem well_risk (hs : Base s) (hu : Short g) (hp : SparseLaw g hh) (hl : 6*top L s < L) :
    g.lot hh (fun a => one (¬Well g a)) ≤ loss L := by
  have ht := Census.union_est (fun a => ¬Well g a)
    (fun x a => ¬Supported g a x (Sizing.index L)) (g.lot hh) univ
    (by intro a ha;simpa [Well] using ha) (fun x _ => tower_risk hs hu hp hl le_rfl x)
  simpa [loss,volume] using ht

theorem loss_top : Tendsto loss atTop (𝓝 0) :=
  ((Sizing.side_grade.pow 3).mul ((Sizing.Grade.const 2).mul
    (Sizing.safe_grade (-400000)))).tiny (by norm_num)

theorem enough (s : ℝ) : ∀ᶠ L : ℕ in atTop, 6*top L s < L := by
  have ht := ((((Sizing.length_grade (width s)).mult 6).frac Sizing.side_recip).tiny
    (by norm_num)).eventually_lt_const zero_lt_one
  filter_upwards [ht,eventually_gt_atTop 0] with L hl hp
  have := (div_lt_one (by positivity : (0:ℝ) < L)).mp hl
  unfold top lengthAt;unfold Sizing.length at this
  exact_mod_cast this

end Dyson.Ramp
