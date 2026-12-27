module
public import Dyson.Return.Correction

@[expose] public section
noncomputable section
namespace Dyson.Patch
open Finset Filter Topology Real Matrix Dyson.Core Dyson.Core.Pointed
open Dyson.Gas Dyson.Screen Dyson.Core.Geometry
open Dyson.Core.Ledger (one one_le one_nn)
open Dyson.Ramp Dyson.Link
open Dyson.Flood
open Dyson.Channel (course_sum column_sum course_pos course_eval)
open Dyson.Core.Bridge (around around_pos around_mono near_le sum_around card_ball)
open Dyson.Alarm (Quiet)
open Dyson.Information (pick pick_eq)
open Dyson.Drag (wind)
open Dyson.Growth (radius factor Size Fast dust)
open Dyson.Ramp (width)
open Dyson.Link (span charge row)
open Dyson.Core.Shelves (schwarz schwarz_sq)
open Dyson.Pool
open Dyson.Core.Sweeps (steps within steps_le steps_symm steps_triangle)
open Dyson.Speed (boost bound bound_nn)
open Dyson.Cuts (jumps strike_nn)
open Dyson.Core.Islands (bottom bottom_spec bottom_small refuge)
open Dyson.Core.Watch (readAt)
open Dyson.Grain (increment)
open Dyson.Cuts (cuts)
open Dyson.Flood (strike)
open Dyson.Return (backAt back_stock center_bound guard_all)
open Dyson.Census (Shield Under)
open Dyson.Growth (radius_size factor_size factor_nn)
open Dyson.Link (fill ext_post)
open scoped Classical

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
attribute [local irreducible] Geometry.ball
variable {L n m j N R d k : ℕ} [NeZero L] {t h s C ε p q b : ℝ}
variable {μ : Mesh L} {r w : Story L} {e : Edge L} {c : Tick L}
variable {B D : Finset (Site L)} {x y i : Site L} {S : Finset (Site L)}
variable {g : Grid L s} {hh : 0 ≤ h} {a : Play L}
variable {f v E : Site L → ℝ} {z : ℝ} {α : Type}
variable {T : World C} {u : Spot T} {X Y Z : World C → ℝ}
variable {F G H : Local C} {P Q : Event C}
variable {u₀ v₀ : Geometry.Point} {D₀ : ℕ} {Z₀ : Finset (Site L)}
variable {a₀ : T.Law} {x₀ y₀ i₀ : T.Point} {l l' : Story T.L}
variable {a₁ : T.Law} {i₁ j₁ x₁ y₁ z₁ : T.Point}

theorem far_volume : Tendsto (fun T : World C => T.L) (cold C) atTop := by
  apply tendsto_atTop.2;intro n
  filter_upwards [(colder C).eventually (eventually_ge_atTop (n:ℝ)),
    (colder C).eventually (Growth.dust_fast.bound (-1))] with T hn ht
  rw [Real.rpow_neg_one] at ht
  exact Nat.cast_le (α:=ℝ) |>.mp (hn.trans
    ((inv_le_inv₀ (Nat.cast_pos.mpr (NeZero.pos T.L) : (0:ℝ) < T.L) T.positive).mp (T.far.trans ht)))

theorem rare_invalid : Rare (fun (T : World C) u => ¬ Valid T.g u.1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) * (2*Ramp.loss n)) atTop (𝓝 0) :=
    (Sizing.side_grade.mul ((Sizing.Grade.const 2).mul ((Sizing.side_grade.pow 3).mul
      ((Sizing.Grade.const 2).mul (Sizing.safe_grade (-900000)))))).tiny (by norm_num)
  intro p
  apply (Swift.far (C:=C) p).mono
  filter_upwards [far_volume.eventually (h.eventually_lt_const zero_lt_one)] with T ht
  rw [abs_of_nonneg (Avg.ge _ fun u => one_nn _)]
  apply T.uniform;intro x
  apply T.sample.rare.trans
  rw [inv_eq_one_div,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos T.L)),mul_comm]
  exact ht.le

def Ready (T : World C) (a : T.Law) (x : T.Point) :=
  Post T.g a x ∧ Shield T.mesh x T.s a

theorem near_size (k : ℕ) : Size (1/2) (fun s => ((k*radius s:ℕ):ℝ)) := by
  simp only [Nat.cast_mul]
  exact ((Size.const _).mul radius_size).weaken (by norm_num)

def Nearby (k : ℕ) (T : World C) (u : Spot T) :=
  ∀ y, Near u.2 y (k*radius T.s) → Ready T u.1 y

theorem rare_nearby (k : ℕ) : Rare (fun (T : World C) u => ¬Nearby k T u) := by
  by_cases hc : 0 < C
  · apply (Swift.of_fast ((vol_size (by norm_num) (near_size k)).mul_fast
      ((exposed_fast hc).sum (Census.risk_fast hc)))).computed
    · exact fun T => Avg.ge _ fun _ => one_nn _
    intro T;apply T.uniform;intro x
    have h (y : T.Point) : T.g.lot T.hh (fun a => Ledger.one (¬ Ready T a y)) ≤
        exposed C T.s + Census.risk C T.s := by
      apply le_trans _ (add_le_add (T.shape.regular.local_prob y) (T.shape.regular.clean.safe y))
      rw [← Avg.add]
      apply Avg.mono;intro a
      unfold Ready Ledger.one;split_ifs <;> norm_num1;tauto
    apply le_trans (Census.union_est (fun a => ¬ Nearby k T (a,x))
      (fun y a => ¬Ready T a y) (T.g.lot T.hh) (ball x (k*radius T.s))
      (by intro a ha;simpa [Nearby,Near] using ha) (fun y _ => h y))
    exact mul_le_mul_of_nonneg_right (card_ball ..) ((Avg.ge _ fun _ => one_nn _).trans (h x))
  intro p;exact ⟨_,Size.rpow p,Eventually.of_forall fun T => (hc T.pos).elim⟩

structure Ordinary (k : ℕ) (T : World C) (a : T.Law) (x : T.Point) : Prop where
  valid : Valid T.g a
  near : Nearby k T (a,x)

theorem rare_ordinary (k : ℕ) :
    Rare (fun (T : World C) u => ¬Ordinary k T u.1 u.2) :=
  (rare_invalid.union (rare_nearby k)).sub fun _ _ h => not_and_or.mp fun he => h ⟨he.1,he.2⟩

theorem Ordinary.sub (h : Ordinary k T a₁ x₁) (he : m ≤ k) : Ordinary m T a₁ x₁ :=
  ⟨h.valid,fun y hy => h.near y (hy.mono (Nat.mul_le_mul_right _ he))⟩

theorem Ordinary.move (h : Ordinary k T a₁ x₁) (hy : Near x₁ y₁ R)
    (he : R+m*radius T.s ≤ k*radius T.s) : Ordinary m T a₁ y₁ :=
  ⟨h.valid,fun y hh => h.near y ((hy.trans hh).mono he)⟩

theorem Ordinary.under (h : Ordinary k T a₁ x₁) :
    Under T.mesh T.s a₁.1 a₁.2 x₁ :=
  T.shape.under h.valid.1 (h.near x₁ (Near.self ..)).2

theorem Ordinary.post (h : Ordinary k T a₁ x₁) : Post T.g a₁ x₁ :=
  (h.near x₁ (Near.self ..)).1

end Dyson.Patch
